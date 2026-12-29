import Langlands.Ngo.Nonstandard.PicardCapRanks
import Langlands.Ngo.Hitchin.PicardDiscProductProof
import Langlands.Ngo.Hitchin.PointedGoodOpenProof

/-! # Picard ranks on the good open from the realized groups -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite IsLocalRing
open Langlands.GroupScheme Langlands.AlgebraicGeometry.Picard Langlands.AbelianScheme
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation (fiber)
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped Langlands.Ngo.Local CategoryTheory.Obj ENat

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Hitchin Langlands.AlgebraicGeometry

attribute [local instance] finite_weylGroup

/-- Defect data on a chart together with neutral ranks realizing the pairing
over the portion of the geometric base used for comparison. -/
def HasGoodCapRanks {ℓ : ℕ} [Fact ℓ.Prime] {Z I S Y : Scheme.{u}} {T : Modules ℓ Z}
    (ω : CondensedQbarPairing ℓ Z T) (d : ℕ) (p : S ⟶ Y) (r : Z ⟶ S) (j : I ⟶ Z) : Prop :=
  ∃ Δ : GeometricDeltaFunction Y, DeltaExtensionInvariant Y Δ ∧
    HasDeltaLoci S (fun x => deltaAtPoint Y Δ (p x)) ∧
    (∃ V : S.Opens, IsGoodOpen p Δ V ∧ Set.range (j ≫ r).base ⊆ V) ∧
    ∀ x ∈ Set.range j.base, HasNeutralCapRanks ω d p Δ r x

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

/-- The two unframed Picard models used for the rank calculation. No
representability assumption on other groups is involved. -/
def HasPicardCapRealization (ω : CondensedQbarPairing ℓ Z T) (d : ℕ) (f : Z ⟶ (U).left)
    (x : Z) : Prop :=
  ∃ (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω) (z : Spec (.of Ω) ⟶ Z),
    z (closedPoint Ω) = x ∧
    let b := z ≫ f
    let t := b ≫ (U).hom
    let Y := Over.mk (projection X (Over.mk t))
    let J := testCentralizer X J₀ (regularParameter X rs a) (Over.mk b)
    ∃ (K : CommGroupScheme Y.left) (j : J ⟶ K),
      CameralPicardDiscs E (FramedFibre.special rs a b) j ∧
      FiniteEtaleSections Y K ∧ (∃ Q : UnframedPicardRepresentation Y K, ProperNeutralPicard Q) ∧
      ∃ L : UnframedPicardRepresentation Y J, SmoothOfRelativeDimension d L.group.X.hom ∧
        RealizesNeutralPairing L.group ω x

theorem HasPicardCapRealization.model [IsSeparated X.hom]
    {ω : CondensedQbarPairing ℓ Z T} {d : ℕ} {f : Z ⟶ (U).left} {x : Z}
    (H : HasPicardCapRealization E D a J₀ ω d f x) : HasPicardCapModel E D a J₀ ω d f x := by
  obtain ⟨Ω, _, _, z, hx, K, j, hd, h⟩ := H
  exact ⟨Ω, inferInstance, inferInstance, z, hx, K, j, hd,
    picardDiscProduct k X Ω ((z ≫ f) ≫ (U).hom) j, h⟩

variable [IsProper X.hom] [GeometricallyConnected X.hom]
    [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N]
    [P.IsReduced] [Finite Θ]
    (β : P.Base) (hk : GoodCharacteristic k β) (W : B.Weyl)
    {R : Over X.left} [IsFinite R.hom] [Etale R.hom] (s : ρ.F.obj (op R))
    (hs : ∀ V : Over X.left, Function.Bijective fun g : V ⟶ R => ρ.F.map g.op s)
    {r : Z ⟶ S} {d : ℕ} {x : Z}

local notation "Δ₀" => cameralDelta X rs a (W.twistedAction E D) (E.twistedCover D)
  (W.twistedAction_invariant E D) R (W.deckSections s hs) (deckCharacterAction act)


include hk in
/-- Compute the rank on the very group used for the pairing by comparing
its kernel with the smooth stack kernel of the normalized comparison. -/
theorem HasPicardCapModel.realizedRanks {p : S ⟶ (U).left} {ω : CondensedQbarPairing ℓ Z T}
    (model : HasPicardCapModel E D a J₀ ω d (r ≫ p) x) :
    HasNeutralCapRanks ω d p Δ₀ r x := by
  obtain ⟨Ω, _, _, z, hx, K, j, hd, hp, hsec, ⟨Q, hQ⟩, L, hL, hω⟩ := model
  let b := z ≫ r ≫ p
  let t := b ≫ (U).hom
  let Y := Over.mk (projection X (Over.mk t))
  let J := testCentralizer X J₀ (regularParameter X rs a) (Over.mk b)
  obtain ⟨hdef, N', hN⟩ := cameralPicardDefectAndSmooth k X β hk B E W R s (W.deckSections s hs)
    hs (W.deckSections_frame s hs) (W.deckSections_coord s hs) D A a (W.twistedAction E D)
    (W.twistedAction_invariant E D) (fun _ => W.twistedAction_chart E D) Ω b j hd hp
  obtain ⟨hJ, hK, hJs, hKs, _⟩ := hd
  have red := picardReductionCover Ω Y J K j (locallyConstantSections _ K hsec) L Q
  obtain ⟨c⟩ := PicardKernelComparison.of_finiteEtale L Q N' hN hQ red
  obtain ⟨a₀, hrank⟩ := (picardAffineRankComparison Ω Y J K j L Q N' c ((Δ₀) Ω b)).mp hdef
  exact ⟨Ω, inferInstance, inferInstance, z, L.group, a₀, hx, hL, hrank, hω⟩

variable [LocallyOfFiniteType A.hom] [QuasiCompact A.hom] [Surjective R.hom]
    (hx : StacksIsProjective X.hom) {I : Scheme.{u}} {j : I ⟶ Z}
    {ω : CondensedQbarPairing ℓ Z T}

include hk hx in
/-- The cameral defect has loci on any chart. Only the codimension inequalities
up to the defect of each point in the comparison open are needed. -/
theorem HasGoodCapRanks.of_picard {p : S ⟶ (U).left}
    (bounds : ∀ y ∈ Set.range (j ≫ r).base, ∀ m ∈ deficientLevels p Δ₀,
      deltaAtPoint (U).left Δ₀ (p y) < m)
    (models : ∀ x ∈ Set.range j.base, HasPicardCapRealization E D a J₀ ω d (r ≫ p) x) :
    HasGoodCapRanks ω d p r j := by
  let π := E.twistedCover D
  obtain ⟨_, _, _, _⟩ := toralTwistCover k P β hk X.hom ρ act B
  have : IsFinite π.left := twistedMap_finite E.cover_equivariant D
  have : Flat π.left := twistedMap_flat E.cover_equivariant D
  have : Surjective π.left := twistedMap_surjective E.cover_equivariant D
  have : Etale (π.left ∣_ rs) := E.twistedCover_etale D
  have := W.finite
  have := W.etale
  have hW := (weylOrderUnit k ι M N P β hk).2
  obtain ⟨inv, loci⟩ := cameralDeltaLoci k X hx A _ _ π rs W.group (W.twistedAction E D)
    (W.twistedAction_invariant E D) a P.weylGroup Θ (weylAction act) R (W.deckSections s hs)
    M (deckCharacterAction act) hW.ne_zero (W.deckSections_isSplitting s hs).deck_free
  have hl := (loci S p).1
  obtain ⟨V, hV⟩ := lociGoodOpen (p := p) (Δ := Δ₀) hl
  refine ⟨Δ₀, inv, hl, ⟨V, hV, fun y hy => (hV y).mpr (bounds y hy)⟩, ?_⟩
  intro x h
  exact HasPicardCapModel.realizedRanks E D a J₀ β hk W s hs
    (HasPicardCapRealization.model E D a J₀ (models x h))

end Langlands.Ngo.Nonstandard
