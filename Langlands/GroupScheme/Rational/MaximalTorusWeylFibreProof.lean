import Langlands.GroupScheme.Rational.MaximalTorusWeylFibreStatement
import Langlands.GroupScheme.Rational.LocalTorusH1FinitenessProof
import Langlands.GroupScheme.Rational.MaximalTorusTransporterDescentProof
import Langlands.GroupScheme.Rational.CrossTorusWeylTransport
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeForwardReduction
import Langlands.GroupScheme.IdentityComponentRationalGalois

/-! # Reduction of a realized Weyl cocycle fibre to torus cohomology -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme.GaloisPointComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme

namespace MaximalTorusWeylFibre

/-- Composition of the inverse of the first transporter with the second. -/
theorem transporter_mul_inv {B : Scheme.{u}} {G : GroupScheme B}
    {T S₀ S : CommGroupScheme B} {i : T.toGrp ⟶ G} {j₀ : S₀.toGrp ⟶ G} {j : S.toGrp ⟶ G}
    {h g : Over.mk (𝟙 B) ⟶ G.X} {e₀ : T ≅ S₀} {e : T ≅ S}
    (hh : i ≫ (G.innerIso h).hom = CommGroupScheme.groupHom e₀.hom ≫ j₀)
    (hg : i ≫ (G.innerIso g).hom = CommGroupScheme.groupHom e.hom ≫ j) :
    j₀ ≫ (G.innerIso (g * h⁻¹)).hom = CommGroupScheme.groupHom (e₀.symm ≪≫ e).hom ≫ j := by
  rw [innerIso_mul_hom, innerIso_inv_hom, ← Category.assoc,
    torusTransport_inverse_square e₀ (G.innerIso h) hh, Category.assoc, hg, ← Category.assoc]
  rfl

variable (F K : Type u) [Field F] [Field K] [Algebra F K]
  {T S₀ S S' : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}

local notation "β" => algebraBaseMap F K
local notation "BC" => CategoryTheory.Functor.map (GroupScheme.baseChange β)
local notation "TC" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange β)
local notation "GK" => baseChanged F K G

private theorem div_mem {k : Type u} [Field k]
    {H : GroupScheme (Spec (CommRingCat.of k))} {U : CommGroupScheme (Spec (CommRingCat.of k))}
    (f : U.toGrp ⟶ H) {a b : rationalPoints H} (ha : a ∈ normalizerPoints f)
    (hb : b ∈ normalizerPoints f)
    (he : (QuotientGroup.mk ⟨a, ha⟩ : relativeWeylGroup f) = QuotientGroup.mk ⟨b, hb⟩) :
    a / b ∈ centralizerPoints f := by
  have h := QuotientGroup.eq_iff_div_mem.mp he
  exact h

/-- For equal Weyl classes, the Galois difference of `g * h⁻¹` lies in the image of `j₀`. -/
theorem difference_mem (hG : IsConnectedReductive G)
    (i : T.toGrp ⟶ G) (j₀ : S₀.toGrp ⟶ G) (j : S.toGrp ⟶ G) (hj₀ : IsMaximalTorus j₀)
    {h g : rationalPoints GK} {e₀ : TC T ≅ TC S₀} {e : TC T ≅ TC S}
    (hh : BC i ≫ ((GK).innerIso h).hom = CommGroupScheme.groupHom e₀.hom ≫ BC j₀)
    (hg : BC i ≫ ((GK).innerIso g).hom = CommGroupScheme.groupHom e.hom ≫ BC j)
    (σ : K ≃ₐ[F] K)
    (hw : torusTransporterWeylCocycle F K i j hg σ = torusTransporterWeylCocycle F K i j₀ hh σ) :
    (g * h⁻¹)⁻¹ * rationalConjugate F K G σ (g * h⁻¹) ∈ (rationalPoints.map (BC j₀)).range := by
  have hc : (g⁻¹ * rationalConjugate F K G σ g) / (h⁻¹ * rationalConjugate F K G σ h) ∈
      centralizerPoints (T := TC T) (BC i) :=
    div_mem (U := TC T) (BC i)
      (inv_mul_rationalConjugate_mem_normalizerPoints_of_transporters F K i j σ
        (g := g) (e := e) hg)
      (inv_mul_rationalConjugate_mem_normalizerPoints_of_transporters F K i j₀ σ
        (g := h) (e := e₀) hh) hw
  have hc' := mem_centralizerPoints_transport e₀ ((GK).innerIso h) hh hc
  rw [comp_innerIso_hom, constantPoint_self] at hc'
  have hZ : torusCentralizer (T := TC S₀) (BC j₀) = SubgroupFunctor.range (BC j₀) := by
    rw [torusCentralizer_baseChange, maximalTorusCentralizer F G hG S₀ j₀ hj₀,
      SubgroupFunctor.range_baseChangeHom]
  rw [← torusCentralizer_carrier_base, hZ] at hc'
  rw [map_mul, map_inv]
  have heq : (g * h⁻¹)⁻¹ * (rationalConjugate F K G σ g * (rationalConjugate F K G σ h)⁻¹) =
      h * ((g⁻¹ * rationalConjugate F K G σ g) / (h⁻¹ * rationalConjugate F K G σ h)) * h⁻¹ := by
    rw [div_eq_mul_inv]
    group
  rw [heq]
  exact hc'

/-- Lift a coboundary through a closed commutative subgroup over the ground field. -/
theorem lift_cocycle (j₀ : S₀.toGrp ⟶ G) (hj₀ : IsClosedSubgroup j₀)
    (x : rationalPoints GK)
    (hfix : ∃ E : IntermediateField F K, FiniteDimensional F E ∧
      ∀ σ ∈ E.fixingSubgroup, rationalConjugate F K G σ x = x)
    (hx : ∀ σ, x⁻¹ * rationalConjugate F K G σ x ∈ (rationalPoints.map (BC j₀)).range) :
    ∃ c, IsFiniteGaloisCocycle F K S₀.toGrp c ∧
      ∀ σ, rationalPoints.map (BC j₀) (c σ) = x⁻¹ * rationalConjugate F K G σ x := by
  have hinj : Function.Injective (rationalPoints.map (BC j₀)) := by
    have : Mono (BC j₀).hom.hom.left := (hj₀.baseChange β).mono
    have : Mono (BC j₀).hom.hom := Over.mono_of_mono_left _
    exact fun _ _ h => (cancel_mono (BC j₀).hom.hom).mp h
  have hnat (σ : K ≃ₐ[F] K) (t : rationalPoints (baseChanged F K S₀.toGrp)) :
      rationalPoints.map (BC j₀) (rationalConjugate F K S₀.toGrp σ t) =
        rationalConjugate F K G σ (rationalPoints.map (BC j₀) t) :=
    (rationalConjugate_naturality F K j₀ σ t).symm
  choose c hc using fun σ => MonoidHom.mem_range.mp (hx σ)
  refine ⟨c, ⟨?_, ?_⟩, hc⟩
  · intro σ τ
    apply hinj
    rw [map_mul, hnat, hc, hc, hc, rationalConjugate_mul, map_mul, map_inv]
    group
  · obtain ⟨E, hE, h⟩ := hfix
    refine ⟨E, hE, fun σ hσ => hinj ?_⟩
    rw [hc, h σ hσ, inv_mul_cancel, map_one]

/-- In a realized Weyl fibre the relative transporter defines a cocycle
on the actual torus over the ground field. -/
theorem exists_cocycle [Algebra.IsAlgebraic F K] (hG : IsConnectedReductive G)
    (i : T.toGrp ⟶ G) (j₀ : S₀.toGrp ⟶ G) (j : S.toGrp ⟶ G) (hj₀ : IsMaximalTorus j₀)
    {h g : rationalPoints GK} {e₀ : TC T ≅ TC S₀} {e : TC T ≅ TC S}
    (hh : BC i ≫ ((GK).innerIso h).hom = CommGroupScheme.groupHom e₀.hom ≫ BC j₀)
    (hg : BC i ≫ ((GK).innerIso g).hom = CommGroupScheme.groupHom e.hom ≫ BC j)
    (hw : ∀ σ, torusTransporterWeylCocycle F K i j hg σ =
      torusTransporterWeylCocycle F K i j₀ hh σ) :
    ∃ c, IsFiniteGaloisCocycle F K S₀.toGrp c ∧ ∀ σ,
      rationalPoints.map (BC j₀) (c σ) = (g * h⁻¹)⁻¹ * rationalConjugate F K G σ (g * h⁻¹) := by
  have : Smooth G.X.hom := hG.smooth
  have : IsAffineHom G.X.hom := hG.isAffineHom
  obtain ⟨E, hE, hfix⟩ := exists_finite_fixing_rationalPoints F K
    (G := G) (fun _ : PUnit.{u+1} => g * h⁻¹)
  exact lift_cocycle F K j₀ hj₀.2.1 (g * h⁻¹) ⟨E, hE, fun σ hσ => hfix σ hσ PUnit.unit⟩
    (fun σ => difference_mem F K hG i j₀ j hj₀ hh hg σ (hw σ))

/-- A common torus cohomology representative suffices for rational conjugacy. -/
theorem conjugate_of_common_representative [CharZero F] [IsAlgClosure F K]
    (hd : MaximalTorusTransporterDescentStatement.{u}) (hG : IsConnectedReductive G)
    (j₀ : S₀.toGrp ⟶ G) (j : S.toGrp ⟶ G) (j' : S'.toGrp ⟶ G)
    (hj₀ : IsMaximalTorus j₀) (hj : IsMaximalTorus j) (hj' : IsMaximalTorus j')
    {x y : rationalPoints GK} {f : TC S₀ ≅ TC S} {f' : TC S₀ ≅ TC S'}
    (hx : BC j₀ ≫ ((GK).innerIso x).hom = CommGroupScheme.groupHom f.hom ≫ BC j)
    (hy : BC j₀ ≫ ((GK).innerIso y).hom = CommGroupScheme.groupHom f'.hom ≫ BC j')
    (r : (K ≃ₐ[F] K) → rationalPoints (baseChanged F K S₀.toGrp))
    (t t' : rationalPoints (baseChanged F K S₀.toGrp))
    (ht : ∀ σ, x⁻¹ * rationalConjugate F K G σ x =
      rationalPoints.map (BC j₀) (t⁻¹ * r σ * rationalConjugate F K S₀.toGrp σ t))
    (ht' : ∀ σ, y⁻¹ * rationalConjugate F K G σ y =
      rationalPoints.map (BC j₀) (t'⁻¹ * r σ * rationalConjugate F K S₀.toGrp σ t')) :
    SubgroupConjugate j j' := by
  refine (hd F K G hG S₀ S j₀ j hj₀ hj).2 S' j' hj' x y f f' hx hy
    (rationalPoints.map (BC j₀) (t⁻¹ * t')) ?_ ?_
  · apply centralizerPoints_le_normalizerPoints
    rw [← torusCentralizer_carrier_base]
    exact range_le_torusCentralizer (T := TC S₀) (BC j₀) _ ⟨_, rfl⟩
  · intro σ
    have hnat : rationalConjugate F K G σ (rationalPoints.map (BC j₀) (t⁻¹ * t')) =
        rationalPoints.map (BC j₀) (rationalConjugate F K S₀.toGrp σ (t⁻¹ * t')) :=
      rationalConjugate_naturality F K j₀ σ _
    rw [ht, ht', hnat, ← map_inv, ← map_mul, ← map_mul]
    apply congrArg (rationalPoints.map (BC j₀))
    rw [map_mul, map_inv]
    group

end MaximalTorusWeylFibre

open MaximalTorusWeylFibre

/-- Finiteness in a realized fibre of the transporter projection to the Weyl group. -/
theorem maximalTorusWeylFibre : MaximalTorusWeylFibreStatement.{u} := by
  intro hd F K _ _ _ _ _ G hG T S₀ i j₀ _hi hj₀ b Gk Tk ik h e₀ hh hfin
  obtain ⟨n, r, _, hr⟩ := hfin
  let emb := rationalPoints.map ((GroupScheme.baseChange b).map j₀)
  -- Record the embeddings realized in this fibre with cohomology representative `r a`.
  let R (a : Fin n) (S : CommGroupScheme (Spec (CommRingCat.of F))) (j : S.toGrp ⟶ G) : Prop :=
    ∃ (g : rationalPoints Gk) (e : Tk ≅ (CommGroupScheme.baseChange b).obj S)
      (hg : ik ≫ (Gk.innerIso g).hom = CommGroupScheme.groupHom e.hom ≫
        (GroupScheme.baseChange b).map j),
      (∀ σ, torusTransporterWeylCocycle F K i j hg σ = torusTransporterWeylCocycle F K i j₀ hh σ) ∧
      ∃ t : rationalPoints (baseChanged F K S₀.toGrp), ∀ σ,
        (g * h⁻¹)⁻¹ * rationalConjugate F K G σ (g * h⁻¹) =
          emb (t⁻¹ * r a σ * rationalConjugate F K S₀.toGrp σ t)
  -- Unused indices can repeat the original embedding.
  have reps (a : Fin n) :
      ∃ (S : CommGroupScheme (Spec (CommRingCat.of F))) (j : S.toGrp ⟶ G),
        IsMaximalTorus j ∧ ((∃ (U : CommGroupScheme (Spec (CommRingCat.of F)))
          (k : U.toGrp ⟶ G), IsMaximalTorus k ∧ R a U k) → R a S j) := by
    by_cases ha : ∃ (U : CommGroupScheme (Spec (CommRingCat.of F))) (k : U.toGrp ⟶ G),
        IsMaximalTorus k ∧ R a U k
    · obtain ⟨S, j, hj, hR⟩ := ha
      exact ⟨S, j, hj, fun _ => hR⟩
    · exact ⟨S₀, j₀, hj₀, fun he => (ha he).elim⟩
  choose S j hj using reps
  refine ⟨n, S, j, fun a => (hj a).1, ?_⟩
  intro U k hk g e hg hw
  obtain ⟨c, hc, he⟩ := exists_cocycle F K hG i j₀ k hj₀
    (h := h) (g := g) (e₀ := e₀) (e := e) hh hg hw
  obtain ⟨a, t, ht⟩ := hr c hc
  have hct (σ : K ≃ₐ[F] K) : (g * h⁻¹)⁻¹ * rationalConjugate F K G σ (g * h⁻¹) =
      emb (t⁻¹ * r a σ * rationalConjugate F K S₀.toGrp σ t) := by
    rw [← ht]
    exact (he σ).symm
  obtain ⟨g', e', hg', _, t', ht'⟩ := (hj a).2 ⟨U, k, hk, g, e, hg, hw, t, hct⟩
  have hx := @transporter_mul_inv _ Gk Tk ((CommGroupScheme.baseChange b).obj S₀)
    ((CommGroupScheme.baseChange b).obj U) ik ((GroupScheme.baseChange b).map j₀)
    ((GroupScheme.baseChange b).map k) h g e₀ e hh hg
  have hy := @transporter_mul_inv _ Gk Tk ((CommGroupScheme.baseChange b).obj S₀)
    ((CommGroupScheme.baseChange b).obj (S a)) ik ((GroupScheme.baseChange b).map j₀)
    ((GroupScheme.baseChange b).map (j a)) h g' e₀ e' hh hg'
  refine ⟨a, ?_⟩
  exact conjugate_of_common_representative F K (G := G) (S₀ := S₀) (S := U) (S' := S a)
    hd hG j₀ k (j a) hj₀ hk (hj a).1
    (x := g * h⁻¹) (y := g' * h⁻¹) (f := e₀.symm ≪≫ e) (f' := e₀.symm ≪≫ e')
    hx hy (r a) t t' hct ht'

/-- Over a nonarchimedean local field of characteristic zero, the maximal tori
in one realized Weyl cocycle fibre meet finitely many rational conjugacy classes. -/
theorem maximalTorusWeylFibre_local
    (F K : Type u) [Field F] [Field K] [Algebra F K] [CharZero F] [IsAlgClosure F K]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
    (T S₀ : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G) (j₀ : S₀.toGrp ⟶ G)
    (hi : IsMaximalTorus i) (hj₀ : IsMaximalTorus j₀) :
    let b := algebraBaseMap F K
    let Gk := (GroupScheme.baseChange b).obj G
    let Tk := (CommGroupScheme.baseChange b).obj T
    let ik := (GroupScheme.baseChange b).map i
    ∀ (h : rationalPoints Gk) (e₀ : Tk ≅ (CommGroupScheme.baseChange b).obj S₀)
      (hh : ik ≫ (Gk.innerIso h).hom = CommGroupScheme.groupHom e₀.hom ≫
        (GroupScheme.baseChange b).map j₀),
    ∃ (n : ℕ) (S : Fin n → CommGroupScheme (Spec (CommRingCat.of F)))
        (j : ∀ a, (S a).toGrp ⟶ G),
      (∀ a, IsMaximalTorus (j a)) ∧
      ∀ (U : CommGroupScheme (Spec (CommRingCat.of F))) (k : U.toGrp ⟶ G),
        IsMaximalTorus k →
        ∀ (g : rationalPoints Gk) (e : Tk ≅ (CommGroupScheme.baseChange b).obj U)
          (hg : ik ≫ (Gk.innerIso g).hom = CommGroupScheme.groupHom e.hom ≫
            (GroupScheme.baseChange b).map k),
          (∀ σ, torusTransporterWeylCocycle F K i k hg σ =
            torusTransporterWeylCocycle F K i j₀ hh σ) → ∃ a, SubgroupConjugate k (j a) := by
  intro b Gk Tk ik h e₀ hh
  exact maximalTorusWeylFibre maximalTorusTransporterDescent F K G hG T S₀ i j₀ hi hj₀
    h e₀ hh (IsMaximalTorus.hasFiniteGaloisH1 K hj₀)

end Langlands.GroupScheme
