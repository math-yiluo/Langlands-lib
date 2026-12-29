import Langlands.Endoscopy.LieKernel.OrdinaryChangeOrbits
import Langlands.Endoscopy.LieKernel.OrdinaryChangeMeasures
import Langlands.Endoscopy.LieKernel.OrdinaryChangeRatio

/-! # The two finite sums under a change of Fourier data -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieTrace HarmonicAnalysis
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

variable {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [Algebra F K]
  {G S H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
  {C : OrdinaryContext K G S H} {D : OrdinaryData G H}
  {ψ ψ' : UnitaryAdditiveCharacter F}
  {P : Kernel G ψ} {R : Kernel S ψ} {Q : Kernel H ψ}
  {P' : Kernel G ψ'} {R' : Kernel S ψ'} {Q' : Kernel H ψ'}
  {y : Space H} {z : Space G}

/-- The two toral constants agree on an image pair by comparison with its common Cartan. -/
theorem b_eq_of_image [IsSepClosure F K] (hgeo : OrdinaryGeometry C D) (hc : C.Compatible P R Q)
    (N : P.Normalization) (M : Q.Normalization) (h : D.image y z) :
    Regular G z ∧ Regular H y ∧ N.b z = M.b y := by
  obtain ⟨d⟩ := (hgeo.2.1 y z).mp h
  obtain ⟨L⟩ := hc.2.1.normalization
  obtain ⟨_, _, he⟩ := hc.2.2.2.1 d.X d.target.Z d.b d.lift d.inner
  obtain ⟨_, _, hf⟩ := hc.2.2.2.2 d.target
  exact ⟨d.X.regular, d.target.Y.regular,
    (he.b_eq hc.1 hc.2.1 N L).trans (hf.b_eq hc.2.2.1 hc.2.1 M L).symm⟩

/-- Two rational points with a common quasi-split image have equal toral constants. -/
theorem b_eq_of_common_image (hc : C.Compatible P R Q) (M : Q.Normalization)
    {y' : Space H} {w : Space S} (d : C.ImageAt y w) (d' : C.ImageAt y' w) :
    M.b y' = M.b y := by
  obtain ⟨L⟩ := hc.2.1.normalization
  obtain ⟨_, _, he⟩ := hc.2.2.2.2 d
  obtain ⟨_, _, he'⟩ := hc.2.2.2.2 d'
  exact (he'.b_eq hc.2.2.1 hc.2.1 M L).trans (he.b_eq hc.2.2.1 hc.2.1 M L).symm

private theorem compare_sums {p p' q q' t l r : ℂ} (hp : p ≠ 0) (hq : q ≠ 0) (hq' : q' ≠ 0)
    (h : p * (p' * q / (p * q') * l) = q * r) : p' * (t * l) = q' * (t * r) := by
  apply mul_left_cancel₀ hq
  calc
    _ = q' * t * (p * (p' * q / (p * q') * l)) := by field_simp
    _ = _ := by rw [h]; ring

set_option maxHeartbeats 750000 in
private theorem first_sum_change [IsSepClosure F K] (hKC : KernelChangeStatement.{u})
    (hgeo : OrdinaryGeometry C D)
    (hc : C.Compatible P R Q) (hc' : C.Compatible P' R' Q')
    (N : P.Normalization) (N' : P'.Normalization) (M : Q.Normalization) (M' : Q'.Normalization)
    (τ : Space G ≃ₗ[F] Space G)
    (hτ : ∀ v w, ψ'.complex (P'.pairing.form v w) = ψ.complex (P.pairing.form v (τ w)))
    (hz : Regular G z) (A : OrdinaryReps K D y z) :
    (∑ i, D.Δ y (A.X.point i) * P'.iHat (A.X.point i) z) =
      (↑(N.ratio N' z / M.ratio M' y) : ℂ) *
        ∑ i, D.Δ y (A.X.point i) * P.iHat (τ (A.X.point i)) z := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : D.image y (A.X.point i) := A.X.reps.mem i
  obtain ⟨hx, -, hb⟩ := b_eq_of_image hgeo hc N M hi
  have hb' := (b_eq_of_image hgeo hc' N' M' hi).2.2
  have hr : N.ratio N' (A.X.point i) = M.ratio M' y := congrArg₂ (· / ·) hb' hb
  rw [iHat_change_ratio hKC hc.1 hc'.1 N N' τ hτ hx hz, hr, mul_left_comm]

set_option maxHeartbeats 750000 in
private theorem reverse_sum_change [IsSepClosure F K] (hKC : KernelChangeStatement.{u})
    (hgeo : OrdinaryGeometry C D)
    (hc : C.Compatible P R Q) (hc' : C.Compatible P' R' Q')
    (N : P.Normalization) (N' : P'.Normalization) (M : Q.Normalization) (M' : Q'.Normalization)
    (σ : Space H ≃ₗ[F] Space H)
    (hσ : ∀ v w, ψ'.complex (Q'.pairing.form v w) = ψ.complex (Q.pairing.form v (σ w)))
    {w : Space S} (d : C.ImageAt y w)
    (hs : ∀ y' ∈ stable H K y, Nonempty (C.ImageAt y' w)) (A : OrdinaryReps K D y z) :
    (∑ j, ∑ k, ((A.classes k).n : ℂ)⁻¹ * D.Δ (A.Z.point k) z *
      Q'.iHat (A.Y.point j) (A.Z.point k)) = (↑(N.ratio N' z / M.ratio M' y) : ℂ) *
      ∑ j, ∑ k, ((A.classes k).n : ℂ)⁻¹ * D.Δ (A.Z.point k) z *
        Q.iHat (σ (A.Y.point j)) (A.Z.point k) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨d'⟩ := hs _ (A.Y.reps.mem j)
  have hk : D.image (A.Z.point k) z := A.Z.reps.mem k
  obtain ⟨-, hu, hb⟩ := b_eq_of_image hgeo hc N M hk
  have hb' := (b_eq_of_image hgeo hc' N' M' hk).2.2
  have hr : N.ratio N' z = M.ratio M' (A.Z.point k) := congrArg₂ (· / ·) hb' hb
  have hj : M.ratio M' (A.Y.point j) = M.ratio M' y :=
    congrArg₂ (· / ·) (b_eq_of_common_image hc' M' d d') (b_eq_of_common_image hc M d d')
  rw [iHat_change_ratio hKC hc.2.2.1 hc'.2.2.1 M M' σ hσ d'.Y.regular hu, hj, ← hr,
    mul_left_comm]

omit [CharZero F] in
private theorem ordinaryAt_points {m n : ℕ} (X : Fin m → Space G) (Y : Fin n → Space H)
    (Z : Orbits H {w | D.image w z}) (c : ∀ k, Orbits H (stable H K (Z.point k)))
    (hx : LieOrbitRepresentatives (rationalPoints G) {x | D.image y x} X)
    (hy : LieOrbitRepresentatives (rationalPoints H) (stable H K y) Y)
    (ha : OrdinaryAt P Q (K := K) (D := D) (y := y) (z := z)
      ⟨⟨m, X, hx⟩, ⟨n, Y, hy⟩, Z, c⟩) :
    P.gamma * (∑ i, D.Δ y (X i) * P.iHat (X i) z) =
      Q.gamma * (∑ j, ∑ k, ((c k).n : ℂ)⁻¹ * D.Δ (Z.point k) z *
        Q.iHat (Y j) (Z.point k)) := ha

omit [CharZero F] in
set_option maxHeartbeats 900000 in
private theorem ordinaryAt_move (hH : IsConnectedReductive H)
    (τ : Space G ≃ₗ[F] Space G) (σ : Space H ≃ₗ[F] Space H)
    (hτg : ∀ (g : rationalPoints G) x, τ (g • x) = g • τ x)
    (hσg : ∀ (g : rationalPoints H) x, σ (g • x) = g • σ x)
    (him : ∀ x, D.image (σ y) (τ x) ↔ D.image y x)
    (A : OrdinaryReps K D y z) (ha : ∀ B : OrdinaryReps K D (σ y) z, OrdinaryAt P Q B) :
    P.gamma * (∑ i, D.Δ (σ y) (τ (A.X.point i)) * P.iHat (τ (A.X.point i)) z) =
    Q.gamma * (∑ j, ∑ k, ((A.classes k).n : ℂ)⁻¹ * D.Δ (A.Z.point k) z *
      Q.iHat (σ (A.Y.point j)) (A.Z.point k)) := by
  have hx := move_representatives (V := {x | D.image (σ y) x}) A.X τ hτg him
  have hy := move_representatives (V := stable H K (σ y)) A.Y σ hσg (stable_map_iff hH σ hσg y)
  exact ordinaryAt_points (D := D) (y := σ y) (z := z)
    (fun i => τ (A.X.point i)) (fun j => σ (A.Y.point j)) A.Z A.classes hx hy
    (ha ⟨⟨_, _, hx⟩, ⟨_, _, hy⟩, A.Z, A.classes⟩)

set_option maxHeartbeats 900000 in
/-- Evaluate the comparison at the moved row and representatives. The same toral
ratio comes out of both sums, and the change of the factor accounts for the indices. -/
theorem ordinaryAt_change [IsSepClosure F K] (hKC : KernelChangeStatement.{u})
    (hH : IsConnectedReductive H) (hgeo : OrdinaryGeometry C D)
    (hc : C.Compatible P R Q) (hc' : C.Compatible P' R' Q')
    (τ : Space G ≃ₗ[F] Space G) (σ : Space H ≃ₗ[F] Space H)
    (hτ : ∀ v w, ψ'.complex (P'.pairing.form v w) = ψ.complex (P.pairing.form v (τ w)))
    (hσ : ∀ v w, ψ'.complex (Q'.pairing.form v w) = ψ.complex (Q.pairing.form v (σ w)))
    (hτg : ∀ (g : rationalPoints G) x, τ (g • x) = g • τ x)
    (hσg : ∀ (g : rationalPoints H) x, σ (g • x) = g • σ x)
    (him : ∀ x, D.image (σ y) (τ x) ↔ D.image y x)
    (hΔ : ∀ x, D.image y x → D.Δ (σ y) (τ x) = P'.gamma * Q.gamma / (P.gamma * Q'.gamma) * D.Δ y x)
    {w : Space S} (d : C.ImageAt y w)
    (hs : ∀ y' ∈ stable H K y, Nonempty (C.ImageAt y' w)) (hz : Regular G z)
    (A : OrdinaryReps K D y z) (ha : ∀ B : OrdinaryReps K D (σ y) z, OrdinaryAt P Q B) :
    OrdinaryAt P' Q' A := by
  obtain ⟨N⟩ := hc.1.normalization
  obtain ⟨N'⟩ := hc'.1.normalization
  obtain ⟨M⟩ := hc.2.2.1.normalization
  obtain ⟨M'⟩ := hc'.2.2.1.normalization
  let L := ∑ i, D.Δ y (A.X.point i) * P.iHat (τ (A.X.point i)) z
  have hL : (∑ i, D.Δ (σ y) (τ (A.X.point i)) * P.iHat (τ (A.X.point i)) z) =
      P'.gamma * Q.gamma / (P.gamma * Q'.gamma) * L := by
    unfold L
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hΔ _ (A.X.reps.mem i), mul_assoc]
  unfold OrdinaryAt
  rw [first_sum_change hKC hgeo hc hc' N N' M M' τ hτ hz A,
    reverse_sum_change hKC hgeo hc hc' N N' M M' σ hσ d hs A]
  apply compare_sums (gamma_ne_zero P) (gamma_ne_zero Q) (gamma_ne_zero Q')
  rw [← hL]
  exact ordinaryAt_move hH τ σ hτg hσg him A ha

omit [CharZero F] in
/-- If there is no rational image in the quasi-split group, the first and reverse
fibres are both empty, even when the row itself is admitted. -/
theorem ordinaryAt_of_no_image [IsSepClosure F K] (hgeo : OrdinaryGeometry C D)
    (hem : ¬ ∃ y w, Nonempty (C.ImageAt y w)) (A : OrdinaryReps K D y z) : OrdinaryAt P Q A := by
  have h : ∀ u v, ¬ D.image u v := by
    intro u v huv
    obtain ⟨d⟩ := (hgeo.2.1 u v).mp huv
    exact hem ⟨u, d.z, ⟨d.target⟩⟩
  have : IsEmpty (Fin A.X.n) := ⟨fun i => h y _ (A.X.reps.mem i)⟩
  have : IsEmpty (Fin A.Z.n) := ⟨fun k => h _ z (A.Z.reps.mem k)⟩
  simp [OrdinaryAt]

end Langlands.Endoscopy.LieKernel
