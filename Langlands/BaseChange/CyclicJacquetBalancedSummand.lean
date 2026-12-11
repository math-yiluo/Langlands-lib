import Langlands.BaseChange.CyclicJacquetBalancedBlocks
import Langlands.BaseChange.CyclicJacquetTableSeparation
import Langlands.BaseChange.KappaNormalizedJacquetLocalCharacter
import Langlands.Representation.Filtration.SingleCentralCharacterSummand

/-! # The equal-row summand of a cyclic Steinberg Jacquet module -/

noncomputable section

namespace Langlands.BaseChange.CyclicJacquetTableRefinement

open GeneralLinear CyclicSteinbergRotationTrace Unramified
open Langlands.CentralCharacterSplitting

universe u v w w'

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
  {m r d : ℕ} (h : m + 1 = r * (d + 1)) (ζ : ℂˣ) (C : BlockShape (m + 1))

attribute [local instance] heckeFieldTopology

set_option hygiene false in
local notation "T" => F.canonicalTopologicalData

set_option hygiene false in
local notation "ρ" => CyclicSteinbergColumnTrace.inducedSteinberg.{u, v} F h ζ

set_option hygiene false in
local notation "J" => (T).normalizedJacquet C ρ

private theorem kappa_eq_one_on_center (hdiv : ∀ i, r ∣ C.size i)
    (κ : F.Carrierˣ →* Circle) (hκ : ∀ a, κ a ^ r = 1)
    (z : Subgroup.center (C.Levi F.Carrier)) :
    κ (determinant (C.leviEmbedding F.Carrier z.val)) = 1 := by
  obtain ⟨a, rfl⟩ := (C.blockScalarCenterEquiv F.Carrier).surjective z
  rw [Parabolic.FlattenedModulusCalculation.determinant_leviEmbedding, map_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  change κ (Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.scalar (Fin (C.size i))
    (a i))) = 1
  rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, map_pow]
  obtain ⟨k, hk⟩ := hdiv i
  rw [hk, pow_mul, hκ, one_pow]

private def HasCentralCharacterSummand {G : Type u} [Group G]
    {V : Type w} [AddCommGroup V] [Module ℂ V] {W : Type w'} [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ G V) (τ : Representation ℂ G W) : Prop :=
  ∃ (χ : Subgroup.center G →* ℂˣ) (P : σ.IntertwiningMap σ),
    let S := centralCharacterSpace σ χ 1
    Nonempty (S.toRepresentation.Equiv τ) ∧
    (∀ x, P x ∈ S) ∧ (∀ x, x ∈ S → P x = x) ∧
    ∀ D : Module.End ℂ V, (∀ z : Subgroup.center G, Commute D (σ (z : G))) →
      Commute D P.toLinearMap

private theorem hasCentralCharacterSummand_of_grade {G : Type u} [Group G]
    {Q : Rep.{w} ℂ G} {k : ℕ} (s : ObjectRepFiltration Q k)
    (χ : Fin k → Subgroup.center G →* ℂˣ) (j : Fin k)
    (hsep : ∀ l, l ≠ j → χ l ≠ χ j)
    (hχ : ∀ (l : Fin k) (z : Subgroup.center G) (x : s.gradedRepresentation l),
      (s.gradedRepresentation l).ρ (z : G) x = (χ l z : ℂ) • x)
    {W : Type w'} [AddCommGroup W] [Module ℂ W] {τ : Representation ℂ G W}
    (e : Nonempty ((s.gradedRepresentation j).ρ.Equiv τ)) :
    HasCentralCharacterSummand Q.ρ τ := by
  obtain ⟨⟨q⟩, P, hPmem, hPfix, hPcomm⟩ := singleCentralCharacterSummand s χ j hsep hχ
  obtain ⟨f⟩ := e
  exact ⟨χ j, P, ⟨q.trans f⟩, hPmem, hPfix, hPcomm⟩

private def HasKappaJacquetSummand
    {V : Type w} [AddCommGroup V] [Module ℂ V] {W : Type w'} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V)
    (τ : Representation ℂ (C.Levi F.Carrier) W) : Prop :=
  let σ := (T).normalizedJacquet C π
  ∃ (χ : Subgroup.center (C.Levi F.Carrier) →* ℂˣ) (P : σ.IntertwiningMap σ),
    let S := centralCharacterSpace σ χ 1
    Nonempty (S.toRepresentation.Equiv τ) ∧
    (∀ x, P x ∈ S) ∧ (∀ x, x ∈ S → P x = x) ∧
    ∀ (κ : F.Carrierˣ →* Circle) (A : Module.End ℂ V) (hA : IsKappaIntertwiner κ π A),
      (∀ a, κ a ^ r = 1) → Commute (kappaNormalizedJacquetEnd C hA) P.toLinearMap

private theorem hasKappaJacquetSummand_of_centralCharacterSummand
    {V : Type w} [AddCommGroup V] [Module ℂ V] {W : Type w'} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V)
    {τ : Representation ℂ (C.Levi F.Carrier) W} (hdiv : ∀ i, r ∣ C.size i)
    (hs : HasCentralCharacterSummand ((T).normalizedJacquet C π) τ) :
    HasKappaJacquetSummand F C (r := r) π τ := by
  obtain ⟨χ, P, he, hPmem, hPfix, hPcomm⟩ := hs
  refine ⟨χ, P, he, hPmem, hPfix, ?_⟩
  intro κ A hA hκ
  apply hPcomm
  intro z
  have hz := kappa_eq_one_on_center F C hdiv κ hκ z
  have hcov := kappaNormalizedJacquetEnd_covariance C hA ((T).leviModulus C) (z : C.Levi F.Carrier)
  rw [hz, Circle.coe_one, one_smul] at hcov
  exact hcov.symm

/-- The equal-row grade is a direct summand, with the shifted centered cyclic
products as factors. The descended determinant-twist intertwiner commutes
with its projection if the character has order dividing the number of rows. -/
def CyclicJacquetBalancedSummandStatement (hr : 0 < r) (hdiv : ∀ i, r ∣ C.size i) : Prop :=
  ‖(ζ : ℂ)‖ = 1 →
  HasKappaJacquetSummand F C (r := r) ρ
    (FiniteTensor.external (balancedTargetBlock.{u, v} hdiv F (d + 1) hr ζ))

set_option allowUnsafeReducibility true in
attribute [local irreducible] CyclicSteinbergColumnTrace.inducedSteinberg

set_option maxHeartbeats 3000000 in
theorem cyclicJacquetBalancedSummand (hr : 0 < r) (hdiv : ∀ i, r ∣ C.size i) :
    CyclicJacquetBalancedSummandStatement.{u, v} F h ζ C hr hdiv := by
  intro hζ
  have hfil := cyclicJacquetTableSeparation.{u, v} F h ζ C
  unfold CyclicJacquetTableSeparationStatement at hfil
  obtain ⟨k, e, s, j, χ, hj, he, hχ, hsep⟩ := hfil hζ hdiv
  obtain ⟨φ⟩ := cyclicJacquetBalancedBlocks.{u, v} F h ζ hdiv (w := e j) hj hr
  have hs : HasCentralCharacterSummand J
      (FiniteTensor.external (balancedTargetBlock.{u, v} hdiv F (d + 1) hr ζ)) :=
    hasCentralCharacterSummand_of_grade s χ j hsep hχ ⟨(he j).some.trans φ⟩
  exact hasKappaJacquetSummand_of_centralCharacterSummand F C ρ hdiv hs

end Langlands.BaseChange.CyclicJacquetTableRefinement
