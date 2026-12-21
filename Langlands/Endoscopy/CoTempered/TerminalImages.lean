import Langlands.Endoscopy.CoTempered.DualSplitting
import Langlands.Endoscopy.Classification.LocalAubertModels
import Langlands.Representation.Smooth.Admissibility.Extension
import Langlands.Representation.CompactCoefficient.GroupTransport
import Langlands.Representation.Aubert.Twisted.ExchangedSupports
import Langlands.Representation.Category.Twist

/-! # The full terminal images of a splitting with assigned dual labels -/

noncomputable section
set_option maxHeartbeats 1200000
open CategoryTheory
namespace Langlands.Endoscopy.CoTempered.DualImages
open Langlands.Endoscopy.Classification Langlands.Aubert.Twisted

universe g r z j
variable {G : Type g} [Group G] [TopologicalSpace G]
    {V : Type r} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ G V}
    {J : Type j} [Fintype J] {U : J → Type z} [∀ b, AddCommGroup (U b)] [∀ b, Module ℂ (U b)]
    {τ : ∀ b, Representation ℂ G (U b)} (S : Summands σ τ)

/-- Each old summand is equivalent to the actual range of its inclusion, even
when the summand and the induced representation have different carrier universes. -/
def rangeEquiv (b : J) : (τ b).Equiv (S.inc b).range.toRepresentation where
  toLinearEquiv := LinearEquiv.ofBijective (S.inc b).toLinearMap.rangeRestrict (by
    refine ⟨?_, (S.inc b).toLinearMap.surjective_rangeRestrict⟩
    intro x y h
    have he : S.inc b x = S.inc b y := congrArg Subtype.val h
    simpa only [S.retract] using congrArg (S.proj b) he)
  isIntertwining' g := LinearMap.ext fun y =>
    Subtype.ext (Representation.IntertwiningMap.isIntertwining _ _ (S.inc b) g y)

variable {L : LocalGroup.{g}} (M : L.AubertModels.{g,z})

/-- The assigned representative is the one with the given full action on `sharp`. -/
def assignedEquiv (a c : L.Irr.{g,z}) (h : M.dual a = c) :
    (M.sharp a).representation.Equiv (L.model c).representation := by
  subst c
  let d := (M.dual a).val
  exact (Classical.choice ((SmoothRep.irreducibleIsoClass_eq_iff_nonempty_equiv
    d.exists_eq.choose_spec.choose (M.irreducible a)).mp d.exists_eq.choose_spec.choose_spec)).symm

variable (e : L.X ≃ₜ* G) (F : SmoothRep.{0,g,r} ℂ L.X ⥤ SmoothRep.{0,g,r} ℂ L.X)
    [F.Additive] (hs : IsSmooth σ)
    {V' : Type r} [AddCommGroup V'] [Module ℂ V'] (ρ : Representation ℂ L.X V')
    (a c : J → L.Irr.{g,z}) (A : J → SmoothRep.{0,g,r} ℂ L.X)
    (src : ∀ b, Representation.Equiv ((τ b).comp e.toMonoidHom) (A b).representation)
    (value : ∀ b, (F.obj (A b)).representation.Equiv (M.sharp (a b)).representation)
    (label : ∀ b, M.dual (a b) = c b)

/-- Identify the ranges after transport to the group on which duality is computed. -/
def rangeIso (b : J) : SmoothRep.pullback e (SmoothRep.of _
    (isSmooth_subrepresentation hs (S.inc b).range)) ≅ A b :=
  SmoothRep.mkIso ((SmoothRep.pullbackEquiv e (rangeEquiv S b)).symm.trans (src b))

/-- Transport the inclusion ranges through one additive functor. `value` compares
its values on the old models with the full extensions used in the assignment. -/
def ofAssignment (total : (F.obj (SmoothRep.pullback e (SmoothRep.of σ hs))).representation.Equiv ρ) :
    DualImages S ρ (fun b => (L.model (c b)).representation) := by
  let Q : ObjectProperty (SmoothRep.{0,g,r} ℂ G) := ⊤
  let P := SmoothRep.pullbackFunctor.{g,g,r} e
  letI : P.Additive := ⟨by intros; rfl⟩
  refine {
    Q := Q
    smooth := hs
    mem := trivial
    partSmooth := fun b => isSmooth_subrepresentation hs (S.inc b).range
    partMem := fun _ => trivial
    F := Q.ι ⋙ P ⋙ F
    total := total
    part := fun b => ?_ }
  exact (SmoothRep.equivOfIso (F.mapIso (rangeIso S e hs A src b))).trans
    ((value b).trans (assignedEquiv M (a b) (c b) (label b)))

/-- If the opposite induction has exchanged supports, the quotient twist in the
total comparison can be removed without twisting the assigned summands. -/
def ofExchangedSupports {K : Subgroup L.X} (D : IndexTwo K) (P : D.Support ρ)
    (total : (F.obj (SmoothRep.pullback e (SmoothRep.of σ hs))).representation.Equiv
      (twist D.character ρ)) : DualImages S ρ (fun b => (L.model (c b)).representation) :=
  ofAssignment S M e F hs ρ a c A src value label (total.trans P.twistEquiv.symm)

/-- A common discrepancy in the choice of extension can also be removed by
postcomposing the entire functor with the inverse twist. This requires the same
character in *every* summand comparison and in the total comparison. -/
def ofCommonCharacter (χ : L.X →* ℂˣ) (hχ : IsOpen (χ.ker : Set L.X))
    (part : ∀ b, (F.obj (A b)).representation.Equiv (twist χ (M.sharp (a b)).representation))
    (total : (F.obj (SmoothRep.pullback e (SmoothRep.of σ hs))).representation.Equiv
      (twist χ ρ)) : DualImages S ρ (fun b => (L.model (c b)).representation) := by
  have hi : IsOpen ((χ⁻¹).ker : Set L.X) := by
    have hk : ((χ⁻¹).ker : Set L.X) = (χ.ker : Set L.X) := by
      ext x
      change (χ x)⁻¹ = 1 ↔ χ x = 1
      exact inv_eq_one
    rw [hk]
    exact hχ
  let T := SmoothRep.twistFunctor.{0,g,r} χ⁻¹ hi
  letI : T.Additive := ⟨by intros; rfl⟩
  exact ofAssignment S M e (F ⋙ T) hs ρ a c A src
    (fun b => (Langlands.twistEquiv χ⁻¹ (part b)).trans
      (equivOfRepresentationEq (twist_inv_twist χ _))) label
    ((Langlands.twistEquiv χ⁻¹ total).trans (equivOfRepresentationEq (twist_inv_twist χ ρ)))

end Langlands.Endoscopy.CoTempered.DualImages
