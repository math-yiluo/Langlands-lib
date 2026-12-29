import Langlands.Ngo.Nonstandard.GeometricCapFibers
import Langlands.Ngo.Hitchin.GeometricPicardRankProof
import Langlands.Ngo.Hitchin.LocallyConstantSectionsProof
import Langlands.Ngo.Hitchin.DeltaExtensionProof
import Langlands.Ngo.Hitchin.WeylDeck
import Langlands.Ngo.Hitchin.TwistedWeylAction
import Langlands.Ngo.ToralTwistCoverProof

/-! # The unframed Hitchin Picard group in the cap calculation -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite IsLocalRing
open Langlands.GroupScheme Langlands.AlgebraicGeometry.Picard Langlands.AbelianScheme
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation (fiber)
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped Langlands.Ngo.Local CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Hitchin Langlands.AlgebraicGeometry

attribute [local instance] finite_weylGroup
attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal

variable {k : Type u} [Field k] {X : Over (Spec (.of k))}
    [SmoothOfRelativeDimension 1 X.hom] {ι : Type v} [Finite ι] {M : Type u} {N : Type z}
    [AddCommGroup M] [AddCommGroup N] {P : RootDatum ι M N}
    {Θ : Type w} [Group Θ] {ρ : EtaleRightTorsor X.left Θ} {act : Θ →* P.Aut}
    {B : ToralTwist X.hom ρ act} {δ : ToralDilation k P} (E : B.Dilation δ)
    (D : LineBundle X.left) {A : Over (Spec (.of k))} (a : Parameter X (E.twistedBase D) A)
    (J₀ : CommGroupScheme (E.twistedBase D).left) {ℓ : ℕ} [Fact ℓ.Prime]
    {Z S : Scheme.{u}} {T : Modules ℓ Z}

private local instance : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom

local notation "rs" => E.twistedRegular D
local notation "U" => regularBase X rs a

/-- Geometric Picard data at one point over the regular base. The pairing is
realized on the unframed group of classes of torsors for the test centralizer. -/
def HasPicardCapModel (ω : CondensedQbarPairing ℓ Z T) (d : ℕ) (f : Z ⟶ (U).left)
    (x : Z) : Prop :=
  ∃ (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω) (z : Spec (.of Ω) ⟶ Z),
    z (closedPoint Ω) = x ∧
    let b := z ≫ f
    let t := b ≫ (U).hom
    let Y := Over.mk (projection X (Over.mk t))
    let J := testCentralizer X J₀ (regularParameter X rs a) (Over.mk b)
    ∃ (K : CommGroupScheme Y.left) (j : J ⟶ K),
      CameralPicardDiscs E (FramedFibre.special rs a b) j ∧ HasPicardDiscProduct X t j ∧
      FiniteEtaleSections Y K ∧ (∃ Q : UnframedPicardRepresentation Y K, ProperNeutralPicard Q) ∧
      ∃ L : UnframedPicardRepresentation Y J, SmoothOfRelativeDimension d L.group.X.hom ∧
        RealizesNeutralPairing L.group ω x

variable [IsProper X.hom] [GeometricallyConnected X.hom]
    [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N]
    [P.IsReduced] [Finite Θ] [Smooth J₀.X.hom] [IsAffineHom J₀.X.hom]
    (β : P.Base) (hk : GoodCharacteristic k β) (W : B.Weyl)
    {R : Over X.left} [IsFinite R.hom] [Etale R.hom] (s : ρ.F.obj (op R))
    (hs : ∀ V : Over X.left, Function.Bijective fun g : V ⟶ R => ρ.F.map g.op s)
    {r : Z ⟶ S} {d : ℕ} {x : Z}

local notation "Δ" => cameralDelta X rs a (W.twistedAction E D) (E.twistedCover D)
  (W.twistedAction_invariant E D) R (W.deckSections s hs) (deckCharacterAction act)

omit [GeometricallyConnected X.hom] [Etale R.hom] in
include hk in
/-- The twisted cameral defect is invariant under extension of the geometric field. -/
theorem capDelta_invariant : DeltaExtensionInvariant (U).left Δ := by
  obtain ⟨_, _, _, _⟩ := toralTwistCover k P β hk X.hom ρ act B
  have : IsFinite (E.twistedCover D).left := twistedMap_finite E.cover_equivariant D
  exact cameralDeltaExtensionInvariant _ X A _ _ (E.twistedCover D) rs W.group
    (W.twistedAction E D) (W.twistedAction_invariant E D) a P.weylGroup Θ (weylAction act)
    R (W.deckSections s hs) M (deckCharacterAction act)

include hk in
/-- The pairing and the Chevalley ranks refer to the same unframed group. -/
theorem HasPicardCapModel.ranks {p : S ⟶ (U).left} {ω : CondensedQbarPairing ℓ Z T}
    (model : HasPicardCapModel E D a J₀ ω d (r ≫ p) x)
    (prem : UnframedPicardPremise.{u}) :
    HasNeutralCapRanks ω d p Δ r x := by
  obtain ⟨Ω, _, _, z, hx, K, j, hd, hp, hsec, ⟨Q, hQ⟩, L, hL, hω⟩ := model
  have inv := capDelta_invariant E D a β hk W s hs
  have hconst := locallyConstantSections _ K hsec
  have H := geometricPicardRank prem k X β hk B E W R s (W.deckSections s hs) hs
    (W.deckSections_frame s hs) (W.deckSections_coord s hs) D A a (W.twistedAction E D)
    (W.twistedAction_invariant E D) (fun _ => W.twistedAction_chart E D) J₀ Z (r ≫ p)
    inv Ω z K j hd hp hsec hconst Q hQ
  obtain ⟨a₀, hrank, -⟩ := (H.2.2.2 L).2
  exact ⟨Ω, inferInstance, inferInstance, z, L.group, a₀, hx, hL, hrank, hω⟩

variable [TopologicalSpace.NoetherianSpace Z] {H C : Db ℓ Z} {c : H ⊗ C ⟶ C}
    {ω : CondensedQbarPairing ℓ Z ((ordinary ℓ Z (-1)).obj H)}

include hk in
/-- A cap product on a radical quotient now uses the actual cameral defect. -/
theorem HasPicardCapModel.geometric {p : S ⟶ (U).left}
    (model : HasPicardCapModel E D a J₀ ω d (r ≫ p) x)
    (prem : UnframedPicardPremise.{u}) (nhd : HasCapNeighbourhood ℓ x)
    {V : Type (u+1)} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    {q : (fiber ℓ Z x).obj ((ordinary ℓ Z (-1)).obj H) →ₗ[PadicAlgCl ℓ] V}
    (hq : IsRadicalProjection ω x q) (hc : HasCapProductModel c x q) :
    HasGeometricCapFiber c ω d p Δ r x :=
  ⟨model.ranks E D a J₀ β hk W s hs prem, nhd, V, inferInstance, inferInstance, q, hq, hc⟩

end Langlands.Ngo.Nonstandard

