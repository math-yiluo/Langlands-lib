import Langlands.GroupScheme.Loop.PositiveQuotient
import Langlands.GroupScheme.Lie.GroupAlgebraCoordinates
import Mathlib.Algebra.Module.LocalizedModule.Int
import Mathlib.RingTheory.Localization.BaseChange

/-! # Lifting deep congruence subgroups through a generic isomorphism -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj TensorProduct

namespace Langlands.GroupScheme.Loop

open Langlands.GroupScheme.Lie PositiveQuotient

namespace DeepLifting

variable {K : Type u} [Field K]
  {G H : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))}

local notation "κ" => CommRingCat.of K
local notation "𝒪" => PowerSeries K
local notation "F₀" => LaurentSeries K

private theorem surjective_generic (f : G ⟶ H)
    (hf : IsIso ((baseChange (Spec.algebraMap 𝒪 F₀)).map f))
    (T : Type u) [CommRing T] [Algebra 𝒪 T] [Algebra F₀ T] [IsScalarTower 𝒪 F₀ T]
    (y : AffinePoints H T) : ∃ x : AffinePoints G T, x ≫ f.hom.hom = y := by
  let e := asIso ((baseChange (Spec.algebraMap 𝒪 F₀)).map f)
  obtain ⟨z, rfl⟩ := (affineBaseChangeEquiv 𝒪 F₀ H T).surjective y
  let w := z ≫ e.inv.hom.hom
  refine ⟨affineBaseChangeEquiv 𝒪 F₀ G T w, ?_⟩
  have h : w ≫ ((baseChange (Spec.algebraMap 𝒪 F₀)).map f).hom.hom = z := by
    have hh : e.inv.hom.hom ≫ e.hom.hom.hom = 𝟙 _ := congrArg (fun a => a.hom.hom) e.inv_hom_id
    change (z ≫ e.inv.hom.hom) ≫ e.hom.hom.hom = z
    rw [Category.assoc, hh, Category.comp_id]
  have he := baseChangePointsEquiv_comp (Spec.algebraMap 𝒪 F₀) f _ w
  rw [h] at he
  exact (Category.assoc _ _ _).trans (congrArg (fun t => (affineBaseTestIso 𝒪 F₀ T).inv ≫ t) he.symm)

variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

private def genericMap (A : CommAlgCat.{u} K) : F₀ →ₐ[𝒪] LaurentSeries A :=
  let i : CommAlgCat.of K K ⟶ A := CommAlgCat.ofHom (Algebra.ofId K A)
  { __ := laurentMap (k := κ) i
    commutes' := fun x => laurentMap_coe (k := κ) i x }

private def res (A : CommAlgCat.{u} K) : PowerSeries A →ₐ[𝒪] LaurentSeries A :=
  ((restrict κ).app A).hom

private theorem specialize (f : G ⟶ H)
    (hf : IsIso ((baseChange (Spec.algebraMap 𝒪 F₀)).map f))
    {T : Type u} [CommRing T] [Algebra 𝒪 T] (j : coordinateAlgebra H →ₐ[𝒪] T)
    (x : AffinePoints G T) (hx : x ≫ f.hom.hom = (pointCoordinates H (A := T)).symm j)
    (A : CommAlgCat.{u} K) (y : (positive (k := κ) H).obj A) (z : T →ₐ[𝒪] LaurentSeries A)
    (hz : z.comp j = (res A).comp (pointCoordinates H (A := PowerSeries A) y)) :
    z.comp (pointCoordinates G x) = pointCoordinates G (A := LaurentSeries A) (back f hf A y) := by
  refine (pointCoordinates_naturality G z x).symm.trans (congrArg (pointCoordinates G (A := LaurentSeries A)) ?_)
  apply (show Function.Injective (G.affinePointsTarget f ((punctured κ).obj A)) from
    (bijective_loops f hf A).injective)
  refine (DFunLike.congr_fun (G.affinePointsTarget_naturality f (CommAlgCat.ofHom z)) x).symm.trans ?_
  change affineMap H z (x ≫ f.hom.hom) = _
  rw [hx, back_spec]
  apply (pointCoordinates H (A := LaurentSeries A)).injective
  refine (pointCoordinates_naturality H z _).trans ?_
  rw [Equiv.apply_symm_apply, hz]
  exact (pointCoordinates_naturality H (res A) y).symm

set_option maxHeartbeats 500000 in
private theorem common_denominator (f : G ⟶ H)
    (hf : IsIso ((baseChange (Spec.algebraMap 𝒪 F₀)).map f)) (s : Finset (coordinateAlgebra G)) :
    ∃ d : ℕ, ∀ c ∈ s, ∃ b : coordinateAlgebra H, ∀ (A : CommAlgCat.{u} K)
      (y : (positive (k := κ) H).obj A),
      res A (PowerSeries.X ^ d) * pointCoordinates G (A := LaurentSeries A) (back f hf A y) c =
        res A (pointCoordinates H (A := PowerSeries A) y b) := by
  let E := ↥(coordinateAlgebra H)
  let T := F₀ ⊗[𝒪] E
  let j : E →ₐ[𝒪] T := Algebra.TensorProduct.includeRight
  obtain ⟨x, hx⟩ := surjective_generic f hf T ((pointCoordinates H (A := T)).symm j)
  obtain ⟨⟨_, d, rfl⟩, hd⟩ := IsLocalizedModule.exist_integer_multiples
    (Submonoid.powers (PowerSeries.X : 𝒪)) (TensorProduct.mk 𝒪 F₀ E 1) s (pointCoordinates G (A := T) x)
  refine ⟨d, fun c hc => ?_⟩
  obtain ⟨b, hb⟩ := hd c hc
  change j b = (PowerSeries.X : 𝒪) ^ d • pointCoordinates G (A := T) x c at hb
  refine ⟨b, fun A y => ?_⟩
  let v := (res A).comp (pointCoordinates H (A := PowerSeries A) y)
  let z : T →ₐ[𝒪] LaurentSeries A := Algebra.TensorProduct.lift (genericMap A)
    v (fun _ _ => Commute.all _ _)
  have hz : z.comp j = v := Algebra.TensorProduct.lift_comp_includeRight' _ _ _
  have hl := specialize f hf j x hx A y z hz
  have hh := congrArg z hb.symm
  rw [map_smul, Algebra.smul_def] at hh
  have hc' : z (pointCoordinates G (A := T) x c) = pointCoordinates G (A := LaurentSeries A) (back f hf A y) c :=
    DFunLike.congr_fun hl c
  rw [hc', show z (j b) = v b from DFunLike.congr_fun hz b] at hh
  have he : algebraMap 𝒪 (PowerSeries A) ((PowerSeries.X : 𝒪) ^ d) = PowerSeries.X ^ d := by
    rw [map_pow]
    exact congrArg (fun u : PowerSeries A => u ^ d) (PowerSeries.map_X (algebraMap K A))
  rw [← he, AlgHom.commutes]
  exact hh

private theorem integral_of_generators {R E S T : Type u}
    [CommRing R] [CommRing E] [CommRing S] [CommRing T]
    [Algebra R E] [Algebra R S] [Algebra R T]
    (r : S →ₐ[R] T) (hr : Function.Injective r) (g : E →ₐ[R] T)
    {s : Set E} (hs : Algebra.adjoin R s = ⊤) (h : ∀ c ∈ s, g c ∈ r.range) :
    ∃ z : E →ₐ[R] S, r.comp z = g := by
  have he : Algebra.adjoin R s ≤ r.range.comap g := Algebra.adjoin_le (fun c hc => h c hc)
  rw [hs] at he
  let e := AlgEquiv.ofInjective r hr
  let v := g.codRestrict r.range (fun c => he (show c ∈ (⊤ : Subalgebra R E) from trivial))
  refine ⟨(e.symm : r.range →ₐ[R] S).comp v, ?_⟩
  ext c
  exact congrArg Subtype.val (e.apply_symm_apply (v c))

private theorem congruent_iff (G : GroupScheme (Spec (CommRingCat.of 𝒪))) [IsAffineHom G.X.hom]
    (n : ℕ) (A : CommAlgCat.{u} K) (x : (positive (k := κ) G).obj A) :
    DiscCongruent G n A x ↔
      (Ideal.Quotient.mkₐ 𝒪 (Ideal.span {(PowerSeries.X : PowerSeries A) ^ n})).comp
        (pointCoordinates G (A := PowerSeries A) x) =
      (Ideal.Quotient.mkₐ 𝒪 (Ideal.span {(PowerSeries.X : PowerSeries A) ^ n})).comp
        (pointCoordinates G (A := PowerSeries A) 1) := by
  let q := Ideal.Quotient.mkₐ 𝒪 (Ideal.span {(PowerSeries.X : PowerSeries A) ^ n})
  change affineMap G q x = 1 ↔ _
  rw [← map_one (affineMap G q), ← (pointCoordinates G).injective.eq_iff,
    pointCoordinates_naturality G q x, pointCoordinates_naturality G q 1]

private theorem cancel_denominator (A : CommAlgCat.{u} K) (n d : ℕ)
    (a b b' : PowerSeries A) (v : LaurentSeries A)
    (h : res A (PowerSeries.X ^ d) * v = res A b)
    (h' : res A (PowerSeries.X ^ d) * res A a = res A b')
    (hb : b - b' ∈ Ideal.span {(PowerSeries.X : PowerSeries A) ^ (n + d)}) :
    ∃ w : PowerSeries A, v = res A (a + PowerSeries.X ^ n * w) := by
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hb
  have hu : IsUnit (res A (PowerSeries.X ^ d)) :=
    IsLocalization.map_units (LaurentSeries A)
      (⟨_, d, rfl⟩ : Submonoid.powers (PowerSeries.X : PowerSeries A))
  refine ⟨w, hu.mul_left_cancel ?_⟩
  rw [h, map_add, mul_add, h', ← map_mul, ← map_add]
  apply congrArg
  rw [add_comm, ← mul_assoc, ← pow_add, Nat.add_comm d n]
  exact sub_eq_iff_eq_add.mp hw

end DeepLifting

open DeepLifting

variable {K : Type u} [Field K]
  {G H : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [LocallyOfFiniteType G.X.hom]

local notation "κ" => CommRingCat.of K

set_option maxHeartbeats 500000 in
/-- A generic isomorphism lifts deep positive loops, uniformly over the coefficient algebra. -/
theorem deepLifting (f : G ⟶ H)
    (hf : IsIso ((baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).map f)) :
    DeepLifting f := by
  obtain ⟨s, hs⟩ := (coordinateAlgebraFiniteType G).out
  obtain ⟨d, hd⟩ := common_denominator f hf s
  refine ⟨d, fun n A y hy => ?_⟩
  let g := pointCoordinates G (A := LaurentSeries A) (back f hf A y)
  let g₀ := pointCoordinates G (A := PowerSeries A) 1
  have h : ∀ c ∈ s, ∃ w : PowerSeries A, g c = res A (g₀ c + PowerSeries.X ^ n * w) := by
    intro c hc
    obtain ⟨b, hb⟩ := hd c hc
    refine cancel_denominator A n d (g₀ c) _ (pointCoordinates H (A := PowerSeries A) 1 b)
      (g c) (hb A y) ?_ ?_
    · have he : res A (g₀ c) = pointCoordinates G (A := LaurentSeries A) (back f hf A 1) c := by
        have h₁ := pointCoordinates_naturality G (res A) 1
        rw [map_one] at h₁
        rw [map_one]
        exact DFunLike.congr_fun h₁.symm c
      rw [he]
      exact hb A 1
    · exact Ideal.Quotient.eq.mp (DFunLike.congr_fun ((congruent_iff H (n + d) A y).mp hy) b)
  have hr : Function.Injective (res A) := HahnSeries.ofPowerSeries_injective
  obtain ⟨z, hz⟩ := integral_of_generators (res A) hr g hs (fun c hc => by
    obtain ⟨w, hw⟩ := h c hc
    exact ⟨_, hw.symm⟩)
  let x := (pointCoordinates G (A := PowerSeries A)).symm z
  have hx : pointCoordinates G (A := PowerSeries A) x = z := Equiv.apply_symm_apply _ _
  refine ⟨x, (integrality (k := κ) H A).1 ?_, (congruent_iff G n A x).mpr ?_⟩
  · have hi : (inclusion (k := κ) G).app A x = back f hf A y := by
      apply (pointCoordinates G (A := LaurentSeries A)).injective
      refine (pointCoordinates_naturality G (res A) x).trans ?_
      rw [hx]
      exact hz
    refine (DFunLike.congr_fun (G.affinePointsTarget_naturality f ((restrict κ).app A)) x).trans ?_
    exact (congrArg (G.affinePointsTarget f ((punctured κ).obj A)) hi).trans (back_spec hf y)
  · rw [hx]
    apply AlgHom.ext_of_adjoin_eq_top hs
    intro c hc
    obtain ⟨w, hw⟩ := h c hc
    have he : z c = g₀ c + PowerSeries.X ^ n * w := hr ((DFunLike.congr_fun hz c).trans hw)
    apply Ideal.Quotient.eq.mpr
    apply Ideal.mem_span_singleton.mpr
    exact ⟨w, sub_eq_iff_eq_add.mpr (he.trans (add_comm _ _))⟩

end Langlands.GroupScheme.Loop
