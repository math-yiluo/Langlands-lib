import Langlands.Endoscopy.Tempered.LeviProductTransferStatement
import Langlands.Endoscopy.Tempered.ResidualFactorTransferStatement

/-! # Restriction of the stable target on a Levi product -/

noncomputable section
namespace Langlands.Endoscopy.Tempered

open MeasureTheory HarmonicAnalysis BaseChange Langlands.Endoscopy.Classification Packet
open scoped Classical

universe b e k v y u v₀ w i g r o

/-- Full packet sum at zero, before division by the component index. -/
def barePacketAtZero {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v₀,w,i,g,r,o} K) (P : ECR.Parameter.{u,v₀,w,i} B.C)
    (R : ECR.Spectrum.PacketAt.{u,v₀,w,i,g,max g (r+1),o} B.S P) :
    Distribution (B.Y.group P.group).X :=
  ∑ j : R.Occ, R.pairing j (P.family.centralRelations.mkQ (0 + P.sArthur)) •
    (B.Y.group P.group).theta (R.label j)

/-- Change coordinates and extend a single test by zero. -/
def chartExtension {Y : Type y} [TopologicalSpace Y] [T2Space Y]
    {Z : Type e} [TopologicalSpace Z] {U : Set Y} (hU : IsOpen U) (δ : Z ≃ₜ U) :
    SchwartzBruhat Z →ₗ[ℂ] SchwartzBruhat Y :=
  (SchwartzBruhat.extendZero hU).comp (Hecke.TestFunction.pullback δ.symm).toLinearMap

/-- Coordinates on the product of the open sets. -/
def productOpenChart {ι : Type b} {Y : ι → Type y} [∀ i, TopologicalSpace (Y i)]
    {Z : ι → Type e} [∀ i, TopologicalSpace (Z i)] (U : ∀ i, Set (Y i))
    (δ : ∀ i, Z i ≃ₜ U i) : (∀ i, Z i) ≃ₜ Set.pi Set.univ U where
  toFun z := ⟨fun i => (δ i (z i)).val, fun i _ => (δ i (z i)).property⟩
  invFun y i := (δ i).symm ⟨y.val i, y.property i trivial⟩
  left_inv z := funext fun i => (δ i).symm_apply_apply (z i)
  right_inv y := Subtype.ext (funext fun i => congrArg Subtype.val ((δ i).apply_symm_apply
    ⟨y.val i, y.property i trivial⟩))
  continuous_toFun := (continuous_pi fun i => continuous_subtype_val.comp
    ((δ i).continuous.comp (continuous_apply i))).subtype_mk _
  continuous_invFun := continuous_pi fun i => (δ i).symm.continuous.comp
    (((continuous_apply i).comp continuous_subtype_val).subtype_mk _)

/-- Zero extension in the product chart. -/
def productExtension {ι : Type b} [Fintype ι] {Y : ι → Type y}
    [∀ i, TopologicalSpace (Y i)] [∀ i, T2Space (Y i)]
    {Z : ι → Type e} [∀ i, TopologicalSpace (Z i)] (U : ∀ i, Set (Y i))
    (hU : ∀ i, IsOpen (U i)) (δ : ∀ i, Z i ≃ₜ U i) :
    SchwartzBruhat (∀ i, Z i) →ₗ[ℂ] SchwartzBruhat (∀ i, Y i) :=
  chartExtension (isOpen_set_pi Set.finite_univ fun i _ => hU i) (productOpenChart U δ)

/-- The product character sum with weights indexed by tuples of occurrences. -/
def leviTarget {ι : Type b} [Fintype ι] [DecidableEq ι]
    {Z : ι → Type e} [∀ i, Group (Z i)] [∀ i, TopologicalSpace (Z i)]
    [∀ i, IsTopologicalGroup (Z i)] [∀ i, SecondCountableTopology (Z i)]
    [∀ i, T2Space (Z i)] [∀ i, LocallyCompactSpace (Z i)]
    [∀ i, TotallyDisconnectedSpace (Z i)] [∀ i, MeasurableSpace (Z i)]
    [∀ i, BorelSpace (Z i)] (κ : ∀ i, Measure (Z i)) [∀ i, (κ i).IsHaarMeasure]
    {L : ι → Type k} [∀ i, Fintype (L i)] (q : ∀ i, L i → ℂ)
    {V : ∀ i, L i → Type v} [∀ i a, AddCommGroup (V i a)] [∀ i a, Module ℂ (V i a)]
    (τ : ∀ i a, Representation ℂ (Z i) (V i a)) (ha : ∀ i a, IsAdmissible (τ i a)) :
    Distribution (∀ i, Z i) :=
  ∑ a : ∀ i, L i, (∏ i, q i (a i)) •
    Character.distribution (Measure.pi κ) (FiniteTensor.external (fun i => τ i (a i)))
      (FiniteTensor.isAdmissible_external (fun i => τ i (a i)) (fun i => ha i (a i)))

/-- Normalization of an ordered split packet, and comparison on all tests of a
finite product from individual comparisons on the open components. -/
def LeviTargetRestrictionStatement : Prop :=
  (∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v₀,w,i,g,r,o} K) (P Q : ECR.Parameter.{u,v₀,w,i} B.C)
    (R : ECR.Spectrum.PacketAt.{u,v₀,w,i,g,max g (r+1),o} B.S P)
    (S : ECR.Spectrum.PacketAt.{u,v₀,w,i,g,max g (r+1),o} B.S Q),
    let t := (B.C.kind P.group).index * (B.C.kind Q.group).index
    (↑t : ℂ)⁻¹ • Distribution.tensor (barePacketAtZero B P R) (barePacketAtZero B Q S) =
      Distribution.tensor (packetAtZero B P R) (packetAtZero B Q S)) ∧
  ∀ {ι : Type b} [Fintype ι] [DecidableEq ι]
    {Z : ι → Type e} [∀ i, Group (Z i)] [∀ i, TopologicalSpace (Z i)]
    [∀ i, IsTopologicalGroup (Z i)] [∀ i, SecondCountableTopology (Z i)]
    [∀ i, T2Space (Z i)] [∀ i, LocallyCompactSpace (Z i)]
    [∀ i, TotallyDisconnectedSpace (Z i)] [∀ i, MeasurableSpace (Z i)]
    [∀ i, BorelSpace (Z i)] (κ : ∀ i, Measure (Z i)) [∀ i, (κ i).IsHaarMeasure]
    {L : ι → Type k} [∀ i, Fintype (L i)] (q : ∀ i, L i → ℂ)
    {V : ∀ i, L i → Type v} [∀ i a, AddCommGroup (V i a)] [∀ i a, Module ℂ (V i a)]
    (τ : ∀ i a, Representation ℂ (Z i) (V i a)) (ha : ∀ i a, IsAdmissible (τ i a)),
    let D := fun i => ∑ a, q i a • Character.distribution (κ i) (τ i a) (ha i a)
    (∀ f, leviTarget κ q τ ha (SchwartzBruhat.piTensor f) = ∏ i, D i (f i)) ∧
    ∀ {Y : ι → Type y} [∀ i, TopologicalSpace (Y i)] [∀ i, T2Space (Y i)]
      (U : ∀ i, Set (Y i)) (hU : ∀ i, IsOpen (U i)) (δ : ∀ i, Z i ≃ₜ U i)
      (F : ∀ i, Distribution (Y i)) (T : Distribution (∀ i, Y i)) (t : ι → ℕ),
      (∀ f, T (SchwartzBruhat.piTensor f) = ∏ i, F i (f i)) →
      (∀ i f, D i f = (t i : ℂ)⁻¹ * F i (chartExtension (hU i) (δ i) f)) →
      ∀ g, (↑(∏ i, t i) : ℂ)⁻¹ * T (productExtension U hU δ g) = leviTarget κ q τ ha g

end Langlands.Endoscopy.Tempered
