import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateBimodule
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateRegularActionProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateAmplifyProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateSingleFrameProof
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # The unpolarized virtual bimodule in right field coordinates -/
noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField Langlands.AbelianScheme Langlands.Global
open Langlands.Global.AdelicFunctoriality Langlands.GaloisRepresentation
open Langlands.Cohomology.EtaleSmoothProperInertia
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open scoped TensorProduct

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.IntegralRepresentation

open Langlands.Global.PrimeToFiniteAdeleCoordinates
open private FixedTuple.traitGeometricResidueChar from
  Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualGenuineFrobenius

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem rightCoordinates {K M A : Type} [Field K] [Field M] [Algebra ℚ M]
    [Ring A] [Algebra ℚ A] [Algebra K A] [Algebra K M] (j : M →ₐ[K] A)
    [Module M A] [IsScalarTower ℚ M A] (hr : ∀ t : M, ∀ x : A, t • x = x * j t)
    {m : ℕ} (b : Module.Basis (Fin m) M A) (F : Type) [CommRing F] [Algebra ℚ F] :
    ∃ B : F ⊗[ℚ] A ≃ₗ[F] (Fin m → F ⊗[ℚ] M),
      (∀ a x i, B ((1 ⊗ₜ[ℚ] a) * x) i =
        ∑ k, (1 ⊗ₜ[ℚ] b.repr (a * b k) i) * B x k) ∧
      ∀ t x i, B (x * (1 ⊗ₜ[ℚ] j t)) i = (1 ⊗ₜ[ℚ] t) * B x i := by
  let E := b.equivFun.restrictScalars ℚ
  let B := (LinearEquiv.baseChange ℚ F A _ E).trans (TensorProduct.piRight ℚ F F (fun _ : Fin m => M))
  have he (c : F) (x : A) (i) : B (c ⊗ₜ[ℚ] x) i = c ⊗ₜ[ℚ] b.repr x i := rfl
  refine ⟨B, ?_, ?_⟩
  · intro a x i
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [mul_add, map_add, Pi.add_apply, hx, hy, Finset.sum_add_distrib]
    | tmul c x =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, he, ← TensorProduct.tmul_sum]
      have H : a * x = ∑ k, b.repr x k • (a * b k) := by
        calc
          a * x = a * (∑ k, b.repr x k • b k) := by rw [b.sum_repr]
          _ = _ := by simp only [Finset.mul_sum, hr, mul_assoc]
      rw [H]
      simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  · intro t x i
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [add_mul, map_add, Pi.add_apply, hx, hy, mul_add]
    | tmul c x =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, he, ← hr, map_smul,
        Finsupp.smul_apply, smul_eq_mul]

set_option maxHeartbeats 1200000 in
private theorem tateCoordinates {S : Scheme.{0}} {X Y : AbelianScheme S} (T : Over S)
    {p : ℕ} {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
    {m : ℕ} (ι : Fin m → (X ⟶ Y)) (π : Fin m → (Y ⟶ X))
    (e : End0 Y ≃ₐ[ℚ] Matrix (Fin m) (Fin m) (End0 X))
    (hι : ∀ i j, ι i ≫ π j = if i = j then 𝟙 X else 0)
    (hs : (∑ i, π i ≫ ι i) = 𝟙 Y)
    (he : ∀ f i j, (e f i j).asHom = comp0 _ _ _ (homToHom0 (ι j))
      (comp0 _ _ _ f.asHom (homToHom0 (π i)))) :
    letI := GroupScheme.Tate.primeToFiniteAdeleModule X.toGrp T hAway
    letI := GroupScheme.Tate.primeToFiniteAdeleModule Y.toGrp T hAway
    ∃ u : Tate.RationalAway Y T p ≃ₗ[PrimeToFiniteAdeles p] (Fin m → Tate.RationalAway X T p),
      ∀ f : End0 Y, ∀ x i, u (Tate.rationalHomMap T (fun n => n.Coprime p) f.asHom x) i =
        ∑ k, Tate.rationalHomMap T (fun n => n.Coprime p) (e f i k).asHom (u x k) := by
  let := GroupScheme.Tate.primeToFiniteAdeleModule X.toGrp T hAway
  let := GroupScheme.Tate.primeToFiniteAdeleModule Y.toGrp T hAway
  let P := fun n : ℕ => n.Coprime p
  let Q := Rationalization.inclusion (C := AbelianScheme S)
  let I := fun i => Tate.rationalHomMap T P (homToHom0 (ι i))
  let J := fun i => Tate.rationalHomMap T P (homToHom0 (π i))
  have hc {A B C : AbelianScheme S} (f : A ⟶ B) (g : B ⟶ C) :
      (Tate.rationalHomMap T P (homToHom0 g)).comp (Tate.rationalHomMap T P (homToHom0 f)) =
        Tate.rationalHomMap T P (homToHom0 (f ≫ g)) := by
    rw [← Tate.rationalHomMap_comp]
    exact congrArg (Tate.rationalHomMap T P) (Q.map_comp f g).symm
  have hsum (x : Tate.RationalAway Y T p) : ∑ i, I i (J i x) = x := by
    have H : (∑ i, homToHom0 (π i ≫ ι i)) = Rationalization.identity Y := by
      change (∑ i, Q.map (π i ≫ ι i)) = 𝟙 _
      rw [← Q.map_sum, hs, Q.map_id]
    have h := LinearMap.congr_fun (congrArg (Tate.rationalHomMap T P) H) x
    rw [map_sum, LinearMap.sum_apply, Tate.rationalHomMap_identity, LinearMap.id_apply] at h
    simpa only [← hc, LinearMap.comp_apply, I, J] using h
  let u : Tate.RationalAway Y T p ≃ₗ[PrimeToFiniteAdeles p] (Fin m → Tate.RationalAway X T p) :=
    { toFun := fun x i => J i x
      invFun := fun y => ∑ i, I i (y i)
      left_inv := hsum
      right_inv := by
        intro y
        funext i
        change J i (∑ k, I k (y k)) = y i
        rw [map_sum, Finset.sum_eq_single i]
        · change ((J i).comp (I i)) _ = _
          simp only [J, I, hc, hι]
          exact LinearMap.congr_fun (Tate.rationalHomMap_identity T P) _
        · intro k _ hki
          change ((J i).comp (I k)) _ = _
          simp only [J, I, hc, hι, ite_eq_right hki]
          change Tate.rationalHomMap T P (Q.map 0) _ = _
          simp
        · simp
      map_add' := fun x y => funext fun i => map_add (J i) x y
      map_smul' := fun c x => funext fun i =>
        Tate.rationalHomMap_primeToFiniteAdeleAction T hAway (homToHom0 (π i)) c x }
  refine ⟨u, fun f x i => ?_⟩
  change J i (Tate.rationalHomMap T P f.asHom x) = _
  conv_lhs => rw [← hsum x, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [he]
  change _ = Tate.rationalHomMap T P (Rationalization.comp X Y X (homToHom0 (ι k))
    (Rationalization.comp Y Y X f.asHom (homToHom0 (π i)))) (u x k)
  rw [Tate.rationalHomMap_comp, Tate.rationalHomMap_comp]
  rfl

variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}
    {A : Type} [Ring A] [Algebra ℚ A] [FiniteDimensional ℚ A]
    {h : RationalProfiniteIntegerAdeleComparison}

set_option maxHeartbeats 1000000 in
private theorem dimensionOfFrame (Y : VirtualTwist v r)
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p) :
    let T := Over.mk (𝟙 (Spec (.of (LocalResidueClosure v.1))))
    letI := GroupScheme.Tate.primeToFiniteAdeleModule Y.abelian.toGrp T hAway
    ((PrimeToFiniteAdeles p ⊗[ℚ] A) ≃ₗ[PrimeToFiniteAdeles p] Tate.RationalAway Y.abelian T p) →
    ∃ d : ℕ, Y.abelian.HasRelativeDimension d ∧ 2 * d = Module.finrank ℚ A := by
  intro T η
  let κ := LocalResidueClosure v.1
  let k₀ := ResidueField (CMIntegralTraitRing v.1)
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  let : CharP κ p := FixedTuple.traitGeometricResidueChar (v := v)
  let : IsAlgClosed κ := IsAlgClosure.isAlgClosed k₀
  have : ConnectedSpace Y.abelian.X.left :=
    GeometricallyConnected.connectedSpace_of_subsingleton Y.abelian.X.hom
  obtain ⟨d, hd⟩ := Langlands.AlgebraicGeometry.smoothConnectedRelativeDimension
    _ _ Y.abelian.X.hom inferInstance inferInstance
  have hu (n : ℕ) (_hn : 0 < n) (hnp : n.Coprime p) : IsUnit (n : Γ(Spec (.of κ), ⊤)) := by
    have hn : (n : κ) ≠ 0 := fun h => (Fact.out : p.Prime).coprime_iff_not_dvd.mp hnp.symm
      ((CharP.cast_eq_zero_iff κ p n).mp h)
    let f : κ →+* Γ(Spec (CommRingCat.of κ), ⊤) := (Scheme.ΓSpecIso (.of κ)).inv.hom
    rw [← map_natCast f n]
    exact (isUnit_iff_ne_zero.mpr hn).map f
  obtain ⟨e⟩ := ((Tate.geometricAdelicRank _ Y.abelian d hd).2 p hu κ (𝟙 _)).2 h hAway
  have : Nontrivial (PrimeToFiniteAdeles p) := by
    obtain ⟨ℓ, hℓ, prime⟩ := Nat.exists_infinite_primes (p + 1)
    let q : Nat.Primes := ⟨ℓ, prime⟩
    have hq : Nat.Coprime q.val p := Nat.coprime_primes prime Fact.out |>.mpr (by omega)
    let w : PrimeToFinitePlace p := ⟨_, natCast_not_mem_primesEquiv_symm p q hq⟩
    exact ⟨0, 1, fun h => zero_ne_one (by simpa using congrArg (eval p w) h : (0 : FiniteCompletion ℚ w.val) = 1)⟩
  refine ⟨d, hd, ?_⟩
  simpa using (e.trans η.symm).finrank_eq

set_option maxHeartbeats 2400000 in
theorem virtualBimodule {K : Type} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}
    (X : VirtualTwist v r) {M : Type} [Field M] [NumberField M]
    (ρ : M →ₐ[ℚ] End0 X.abelian) (g : M)
    {A : Type} [Ring A] [Nontrivial A] [Algebra ℚ A] [FiniteDimensional ℚ A]
    [Algebra K A] [Algebra K M] (j : M →ₐ[K] A)
    {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p) :
    VirtualBimoduleStatement X ρ g j hAway := by
  intro hρ hg hc hreg
  let : Module M A := Module.compHom A (j.toRingHom.toOpposite fun x y => (Commute.all x y).map j)
  have hr : ∀ t : M, ∀ x : A, t • x = x * j t := fun _ _ => rfl
  have : IsScalarTower ℚ M A := IsScalarTower.of_algebraMap_smul fun q x => by
    rw [hr, show j (algebraMap ℚ M q) = algebraMap ℚ A q from j.toRingHom.toRatAlgHom.commutes q,
      ← Algebra.commutes, Algebra.smul_def]
  have := Module.Finite.of_restrictScalars_finite ℚ M A
  let m := Module.finrank M A
  let b := Module.finBasis M A
  let δ := (Matrix.scalar (Fin m)).comp ρ.toRingHom
  obtain ⟨L, hL, hK, hC, hZ⟩ := virtualRegularAction j g ρ.toRingHom b hr hreg hρ hc
  obtain ⟨Y, ι, π, e, hι, hs, he, hF⟩ := virtualAmplification X m
  let act := (e.symm.toRingEquiv.toRingHom.comp L).toRatAlgHom
  let σ := e.symm.toRingEquiv.toRingHom.comp δ
  have ea (a) : e (act a) = L a := e.apply_symm_apply _
  have et (t) : e (σ t) = δ t := e.apply_symm_apply _
  have ef : e Y.frobenius = δ g := by rw [hF, ← hg]; rfl
  let T := Over.mk (traitAwayPoint v).hom
  let := GroupScheme.Tate.primeToFiniteAdeleModule X.abelian.toGrp T hAway
  let := GroupScheme.Tate.primeToFiniteAdeleModule Y.abelian.toGrp T hAway
  obtain ⟨_,u,hu⟩ := virtualSingleFrame X ρ g hAway hρ hg hc
  obtain ⟨B,hB,hB'⟩ := rightCoordinates j hr b (PrimeToFiniteAdeles p)
  obtain ⟨w,hw⟩ := tateCoordinates T hAway ι π e hι hs he
  let η := (B.trans (LinearEquiv.piCongrRight fun _ => u)).trans w.symm
  have hwη (x) (i) : w (η x) i = u (B x i) := by
    change w (w.symm _) i = _
    rw [w.apply_symm_apply]
    rfl
  refine ⟨Y, act, σ, dimensionOfFrame Y hAway η, ?_, ?_, e.injective ((et g).trans ef.symm),
    ?_, ?_, η, ?_, ?_⟩
  · intro s t H
    let i : Fin m := ⟨0, Module.finrank_pos⟩
    apply hρ
    have H' : δ s = δ t := (et s).symm.trans ((congrArg e H).trans (et t))
    simpa [δ] using congrArg (fun f => f i i) H'
  · intro t
    apply e.injective
    rw [et, ea]
    exact (hK t).symm
  · intro a t
    exact (hC a t).map e.symm
  · intro f
    have H : f ∈ σ.range ↔ e f ∈ δ.range := by
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨t, (et t).symm⟩
      · rintro ⟨t, ht⟩
        exact ⟨t, e.injective ((et t).trans ht)⟩
    rw [H, hZ, ← ef]
    simp only [← ea, Commute, SemiconjBy, ← map_mul e, e.injective.eq_iff]
  · intro a x
    apply w.injective
    funext i
    refine (hw (act a) (η x) i).trans ?_
    rw [hwη, hB, map_sum, ea]
    apply Finset.sum_congr rfl
    intro k _
    rw [hwη, hL]
    exact hu _ _
  · intro t x
    apply w.injective
    funext i
    refine (hw (σ t) (η x) i).trans ?_
    rw [hwη, hB', et, Finset.sum_eq_single i]
    · simp only [δ, RingHom.comp_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq, hwη]
      exact hu _ _
    · intro k _ hki
      rw [show δ t i k = 0 from Matrix.diagonal_apply_ne (fun _ => ρ t) hki.symm]
      change Tate.rationalHomMap T (fun n => n.Coprime p) (0 : Hom0 X.abelian X.abelian) _ = 0
      simp
    · simp

end Langlands.Shimura.PEL.KottwitzPointCount
