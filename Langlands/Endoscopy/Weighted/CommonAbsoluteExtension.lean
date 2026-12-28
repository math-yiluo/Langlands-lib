import Langlands.Endoscopy.Weighted.CommonStableTarget
import Langlands.Endoscopy.Weighted.CommonTargetExtension
import Langlands.Endoscopy.Weighted.DiagramRootEmbedding

/-! # Absolute multiplier with model-normalized extensions -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted
open Langlands.Endoscopy.Weighted.Unramified
open Nonstandard CentralProjection RationalLie GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy
open DiagramReferenceCoordinates DiagramUnramifiedCharts DiagramUnramifiedAlignment
open scoped GeometricLie

attribute [local instance] diagramTopology affineGroup affineSource affineTarget affineEndo affineFixed

universe a b d e m v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
  {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}
  {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O} {M : DiagramLeviModel C}
  {j : P.L.rows.regular}  {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified O ε} {s c h b₀ g p n : DiagramPinned F (SeparableClosure F)}
  {L : DiagramLieData s c h b₀ g} {U : DiagramReferenceCoordinates D L.D s.datum}
  {W : U.Comparison Q} {Y : DiagramUnramifiedCharts Q L U}
  {I : DiagramInnerData L p} {S : DiagramShiftData I n}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

variable {A : DiagramUnramifiedAlignment Y S} {r : Differential W}
  {gamma u₀ : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

local notation "Ω" => SeparableClosure F
set_option maxHeartbeats 2200000

open Principal TorusAbelianization LocalDuality GeometricIntegralForms LatticeExponential
open scoped GroupScheme.Lie.FieldLie
set_option maxRecDepth 4096
open GeometricLie StableOrbit LeviCoverIndexProof
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000

local instance : IsAffineHom D.H.X.hom := D.redH.isAffineHom

namespace DiagramLeviModel
variable (M : DiagramLeviModel C)
  (level : ∀ k : P.M, k.val ∈ P.R.measure.K → k ∈ P.L.U.source.K)

/-- The source extension at the Levi origin for the intersection with
the ambient hyperspecial subgroup. -/
def sourceExtension : ExtensionData P.L.P where
  K := P.R.measure.K.comap P.M.subtype
  o := M.origin
  χ := P.L.U.source.char
  trivial k hk := P.L.U.source.trivial k (level k hk)

theorem mem_coset_iff (x : P.L.X) :
    x ∈ (M.sourceExtension level).coset ↔ P.L.incl x ∈ P.R.coset := by
  obtain ⟨k, rfl⟩ := (P.L.P.left_bijective M.origin).surjective x
  change P.L.P.left k M.origin ∈ _ ↔ P.L.incl (P.L.P.left k M.origin) ∈ _
  rw [C.coordinates.incl, M.ambient]
  have hs : P.L.P.left k M.origin ∈ (M.sourceExtension level).coset ↔ k.val ∈ P.R.measure.K :=
    (P.L.P.chart M.origin).injective.mem_set_image
  exact hs.trans (P.R.space.chart P.R.point).injective.mem_set_image.symm

theorem sourceLift_eq_iff {x : P.L.X} (hx : P.L.incl x ∈ P.R.coset) :
    P.L.U.source.lift = (M.sourceExtension level).value ↔ P.L.U.source.lift x = 1 := by
  have hm := (M.mem_coset_iff level x).mpr hx
  constructor
  · intro he
    rw [he, (M.sourceExtension level).value_of_mem hm]
  · intro he
    funext y
    exact (P.L.U.source.lift_eq he y).trans ((M.sourceExtension level).rebase hm y)

end DiagramLeviModel

namespace Unramified
namespace DiagramLevi.TargetChart
variable (T : C.TargetChart)

/-- The value of the normalized extension is one at the original
regular argument, even when only the torsion part of its transported
Jordan decomposition lies in the integral subgroup. -/
theorem value_original (hk : T.KillsCover) (hb : WaldspurgerGroupBound F D.H) {x : P.L.X'}
    (U₀ : RegularDiagramFibre O (C.target x)) {J₀ : DiagramJordan D (C.target x)}
    (V : IntegralRepresentative O J₀)
    (E : DiagramExponentialProduct A r (MulAut.conj V.y (C.target x)) V.J.unipotent) :
    T.extension.value x = 1 := by
  have h := T.original hk hb U₀ V E T.origin.val T.origin.property
  obtain ⟨a, ha⟩ := (P.L.Q.left_bijective T.origin.val).surjective x
  change P.L.Q.left a T.origin.val = x at ha
  rw [← ha, P.L.U.target.left, mul_eq_right] at h
  rw [← ha]
  exact (T.extension.value_chart a).trans h

end DiagramLevi.TargetChart

namespace CommonTwists.Refined
open CoveringLevi SimultaneousTransfer
variable {B₀ : IntegralMatching C M j A r gamma u₀} {D₀ : CommonTwists B₀}
  {i : D₀.Twists} {J : D₀.Refined} {T₀ : CommGroupScheme (Spec (CommRingCat.of F))}
  {C₁ : J.toShift.shifted.PinnedChart T₀}
  (level : ∀ k : P.M, k.val ∈ P.R.measure.K → k ∈ P.L.U.source.K)
  (T : C.TargetChart)

theorem SourceParameter.value_initial
    {P₀ : J.toShift.shifted.TorusPlacement (J.schemeInclusion i)}
    (S₀ : J.SourceParameter i P₀) (hb : WaldspurgerGroupBound F D.G) :
    (M.sourceExtension level).value
      (P.L.P.left (B₀.levi.equiv (J.initialPoint i).val) (D₀.torsionPoint i).val) = 1 := by
  have hl (a : rationalPoints D.G) (ha : a ∈ D.M.integralPoints) :
      B₀.levi.equiv a ∈ (M.sourceExtension level).K := by
    change (B₀.levi.equiv a).val ∈ P.R.measure.K
    rw [B₀.levi.equiv_val]
    rw [B₀.levi.intersection] at ha
    exact ha
  have ht : (D₀.torsionPoint i).val ∈ (M.sourceExtension level).coset :=
    ⟨_, hl _ (D₀.torsionCoordinate i).property.1, (D₀.torsionCoordinate i).property.2⟩
  rw [ExtensionData.value_left, ExtensionData.value_of_mem _ ht, mul_one]
  exact S₀.initial_trivial hb (fun a ha => level _ (hl a ha))

namespace FullTorus
variable (V₀ : J.FullTorus C₁ i) (r₀ : C₁.RootConditions)

/-- The absolute multiplier formed directly from the two model-normalized
extensions. Its definition is independent of any auxiliary lift origins. -/
def normalizedMultiplier : ℂˣ :=
  (V₀.pinning r₀).multiplier T.extension (M.sourceExtension level) (P.L.q j.val)
    (P.L.P.left (B₀.levi.equiv (J.initialPoint i).val) (D₀.torsionPoint i).val)

variable {P₀ : J.toShift.shifted.TorusPlacement (J.schemeInclusion i)}
  (S₀ : J.SourceParameter i P₀) (hk : T.KillsCover)
  (U₀ : RegularDiagramFibre O (C.target (P.L.q j.val)))
  {J₀ : DiagramJordan D (C.target (P.L.q j.val))} (V : IntegralRepresentative O J₀)
  (hg : gamma = MulAut.conj V.y (C.target (P.L.q j.val))) (hu : u₀ = V.J.unipotent)

include S₀ hk U₀ hg hu in
theorem normalizedMultiplier_eq
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {Y₀ : Type*} {A₀ : TwistedSpace (rationalPoints G) Y₀} {U' : TwistedUnit A₀}
    {m₀ : D.G ⟶ G} (N : TwistedLeviModel A₀ U' m₀) (hn : D.HasRootNorms) :
    (V₀.normalizedMultiplier level T r₀ : ℂ) = (V₀.pinning r₀).relative := by
  obtain ⟨hb, hb'⟩ := D.bounds_of_norms N hn
  have he := B₀.parameter.product
  rw [hg, hu] at he
  rw [normalizedMultiplier, (V₀.pinning r₀).multiplier_eq _ _ _ _ (V₀.restriction r₀),
    T.value_original hk hb' U₀ V he, S₀.value_initial level hb, inv_one, one_mul,
    Units.val_one, mul_one]

end FullTorus

namespace LeviData
variable {r₀ : C₁.RootConditions} (D₁ : J.LeviData C₁ r₀ i)

theorem κ_eq_normalizedMultiplier
    (hs : P.L.U.source.lift = (M.sourceExtension level).value)
    (ht : P.L.U.target.lift = T.extension.value) :
    D₁.κ = D₁.V.normalizedMultiplier level T r₀ := by
  apply Units.ext
  rw [D₁.scalar, FullTorus.normalizedMultiplier,
    (D₁.V.pinning r₀).multiplier_eq _ _ _ _ (D₁.V.restriction r₀), hs, ht]

end LeviData
end CommonTwists.Refined
end Unramified
end Langlands.Endoscopy.Weighted
