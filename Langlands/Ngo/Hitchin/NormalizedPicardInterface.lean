import Langlands.Ngo.Hitchin.FixedTorusSections
import Langlands.Ngo.Hitchin.NormalizedPicardStabilizer
import Langlands.Ngo.Hitchin.LocallyConstantSections

/-! # The normalized Picard interface under the fixed torus condition

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.8. For the normalized fixed torus
`J♭` of the marked component of a split cameral cover over a geometric curve, the finite
étale property of its sections is replaced by the actual condition of Lemma 4.8.4: the fixed
torus of the stabilizer of the marked component is finite and unramified. Under this
condition the sections of `J♭` are locally constant, and the unframed Picard group of `J♭`
exists with proper identity component, granted the named Picard premise.
-/

noncomputable section
universe u d e w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin

open ComponentDeck

/-- **Normalized Picard interface** (Ngô, Proposition 4.8.2(2) and Lemma 4.8.4). Granted the
named Picard premise, on a geometric curve: if the fixed torus of the stabilizer of the marked
cameral component is finite and unramified and the order of the stabilizer is invertible in
`k`, then the sections of `J♭` on the families of the curve are locally constant, and the
unframed Picard group of `J♭` exists and has proper identity component. -/
def NormalizedPicardInterfaceStatement : Prop :=
  NormalizedPicardPremise.{u, d, u, max e u w} →
  ∀ {B : Scheme.{u}} {X : Over B} {T C P : Over X.left} {H : GroupScheme X.left}
    {D : Type w} [Group D] {Λ : Type e} {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    {R : RootDatum Λ M N} (δ : D →* R.Aut)
    {π : T ⟶ C} {F : DeckSections P H (weylAction δ)} {α : SchemeAction H T}
    {hπ : α.IsInvariant π} {k : Type u} [Field k] [IsAlgClosed k] {s : Spec (.of k) ⟶ B}
    {a : Parameter X C (Over.mk s)} {t : Spec (.of k) ⟶ T.left} {r : Spec (.of k) ⟶ P.left}
    {L : Subgroup (SemidirectProduct R.weylGroup D (weylAction δ)) ×
      Subgroup (SemidirectProduct R.weylGroup D (weylAction δ))}
    (A : SplitComponent X π F α hπ a t r L) {I : Type d} [Fintype I] [Fintype L.2]
    {J K V : CommGroupScheme (family X (Over.mk s)).left}
    [IsAffineHom J.X.hom] [Smooth J.X.hom] [IsAffineHom V.X.hom] [Smooth V.X.hom]
    (E : UnitRestriction A.projection.left J) (U : PowerCoordinates J K I)
    (b : Module.Basis I ℤ N) (Q : PowerCoordinates K V L.2)
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
    [IsFinite (fixedTorus k b ((cameralRepresentation δ).comp L.2.subtype)).X.hom]
    [FormallyUnramified (fixedTorus k b ((cameralRepresentation δ).comp L.2.subtype)).X.hom],
    CurveProperties A.projection.left (Hitchin.projection X (Over.mk s)) →
    IsUnit (Fintype.card L.2 : k) →
    HasLocallyConstantSections (Over.mk (Hitchin.projection X (Over.mk s)))
        (Q.fixedGroup (A.fixedAction δ E U b)) ∧
      ∃ R' : UnframedPicardRepresentation (Over.mk (Hitchin.projection X (Over.mk s)))
        (Q.fixedGroup (A.fixedAction δ E U b)), ProperNeutralPicard R'

/-- The interface follows from local constancy of finite étale sections and the proper
neutral Picard statement at the stabilizer: by the fixed torus calculation, the finite
unramified fixed torus makes the sections of `J♭` finite étale. -/
theorem normalizedPicardInterface (hlc : LocallyConstantSectionsStatement.{u})
    (hpn : NormalizedProperNeutralAtStabilizerStatement.{u, d, e, w}) :
    NormalizedPicardInterfaceStatement.{u, d, e, w} := by
  intro hprem B X T C P H D _ Λ M N _ _ R δ π F α hπ k _ _ s a t r L A I _ _ J K V _ _ _ _
    E U b Q _ _ _ _ _ hc hcard
  have hfe := SplitComponent.fixedGroup_finiteEtaleSections δ A E U b Q hc
  exact ⟨hlc _ _ hfe, hpn hprem δ A E U b Q hc hcard hfe⟩

end Langlands.Ngo.Hitchin
