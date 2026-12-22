import Langlands.Ngo.Hitchin.PointedGoodOpen
import Langlands.Ngo.Support.DeltaRegularityProof
import Langlands.AbelianScheme.ChevalleyRanksWellDefinedProof
import Langlands.AlgebraicGeometry.FlatCodimensionProof
import Langlands.Ngo.DeltaCodimension.PointedEscapeProof
import Langlands.Ngo.Hitchin.CameralDeltaLociProof
import Langlands.Ngo.Hitchin.DeckSplitting
import Langlands.Ngo.Hitchin.LineTwistProperty
import Langlands.Ngo.GoodCharacteristicProof
import Langlands.Ngo.ToralTwistCoverProof
import Langlands.Ngo.DeltaStrataProof

/-! # Good opens from closed upper loci and the pointed codimension estimate -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open Langlands.AlgebraicGeometry.AlgebraicSpace Langlands.AbelianScheme Langlands.Ngo.Support
open Langlands.Ngo.DeltaCodimension
open scoped ENat

universe u v w z

namespace Langlands.Ngo.Hitchin

section

variable {B A : Scheme.{u}} (p : B ⟶ A) (Δ : GeometricDeltaFunction A)

theorem goodOpen (hc : ∀ d, IsClosed {x : B | d ≤ deltaAtPoint A Δ (p x)}) :
    ∃ V : B.Opens, IsGoodOpen p Δ V := by
  classical
  by_cases h : ∃ d, d ∈ deficientLevels p Δ
  · refine ⟨⟨_, (hc (Nat.find h)).isOpen_compl⟩, fun x => ?_⟩
    change ¬ Nat.find h ≤ deltaAtPoint A Δ (p x) ↔ _
    exact ⟨fun hx _ hd => lt_of_lt_of_le (lt_of_not_ge hx) (Nat.find_min' h hd),
      fun hx => not_le.mpr (hx _ (Nat.find_spec h))⟩
  · exact ⟨⊤, fun x => ⟨fun _ d hd => (h ⟨d, hd⟩).elim, fun _ => Set.mem_univ x⟩⟩

variable {p Δ} {V : B.Opens}

theorem IsGoodOpen.at_first (h : IsGoodOpen p Δ V) {d : ℕ}
    (hd : IsLeast (deficientLevels p Δ) d) :
    (V : Set B)ᶜ = ⋃ m ≥ d, pointedAnisotropicDeltaStratum p (deltaAtPoint A Δ) m := by
  ext x
  change (¬ x ∈ V) ↔ _
  rw [h x, Set.mem_iUnion]
  constructor
  · intro hx
    have hle : d ≤ deltaAtPoint A Δ (p x) :=
      le_of_not_gt fun hlt => hx fun _ hm => hlt.trans_le (hd.2 hm)
    exact ⟨deltaAtPoint A Δ (p x), Set.mem_iUnion.mpr ⟨hle, rfl⟩⟩
  · rintro ⟨m, hm⟩ hx
    obtain ⟨hle, heq⟩ := Set.mem_iUnion.mp hm
    change deltaAtPoint A Δ (p x) = m at heq
    exact (hx _ hd.1).not_ge (heq.symm ▸ hle)

theorem IsGoodOpen.contains (h : IsGoodOpen p Δ V) {b : ℕ}
    (he : ∀ d : ℕ, schemeCodim (pointedAnisotropicDeltaStratum p (deltaAtPoint A Δ) d) <
      (d : ℕ∞) → b < d) :
    {x : B | deltaAtPoint A Δ (p x) ≤ b} ⊆ V :=
  fun x hx => (h x).mpr fun d hd => lt_of_le_of_lt hx (he d hd)

theorem lociGoodOpen (h : HasDeltaLoci B (fun x => deltaAtPoint A Δ (p x))) :
    ∃ V : B.Opens, IsGoodOpen p Δ V :=
  goodOpen _ _ fun d => (h.2 d).1

/-- Compute the affine dimension at the scheme point using the Chevalley
quotient of the identity component of its geometric fibre. -/
theorem affineDimension_of_ranks {S : Scheme.{u}} (P : CommGroupScheme S)
    (hs : Smooth P.X.hom) (s : S) {a d : ℕ}
    (hr : HasChevalleyRanks ((CommGroupScheme.baseChange (geometricPoint S s)).obj P) a d) :
    HasAffineDimensionAt P s d := by
  obtain ⟨J, j, hj, _, _⟩ := RelativeIdentityComponent.smoothExistence S P.toGrp hs
  have : IsOpenImmersion j.hom.hom.left := hj.isOpenImmersion
  have : Mono j.hom.hom := Over.mono_of_mono_left _
  have : IsCommMonObj J.X := isCommMonObj_of_mono j
  let H : CommGroupScheme S := { toGrp := J }
  let i : H ⟶ P := Additive.ofMul j
  let z := geometricPoint S s
  have hi : IsRelativeIdentityComponent P.toGrp (CommGroupScheme.groupHom i) := hj
  have hz := RelativeIdentityComponent.smoothBaseChange S P.toGrp hs H.toGrp
    (CommGroupScheme.groupHom i) hi _ z
  obtain ⟨⟨D, q, hq, _, hd⟩, _⟩ := GeometricChevalley.on_component
    (i := (CommGroupScheme.baseChange z).map i) hz
    (inferInstanceAs (Smooth (Limits.pullback.snd P.X.hom z))) hr
  exact ⟨H, i, hi, D, q, hq, hd⟩

/-- The geometric comparison refers to the specified group on the flat chart.
Only the bound at the particular level of a point is used. -/
theorem IsGoodOpen.regular (h : IsGoodOpen p Δ V) (hinv : DeltaExtensionInvariant A Δ)
    {S : Scheme.{u}} (r : S ⟶ B) [Flat r] (hV : Set.range r ⊆ V)
    (P : CommGroupScheme S) (n : ℕ) (hn : SmoothOfRelativeDimension n P.X.hom)
    (hr : ∀ (K : Type u) [Field K] [IsAlgClosed K] (z : Spec (.of K) ⟶ S),
      ∃ a, HasChevalleyRanks ((CommGroupScheme.baseChange z).obj P) a (Δ K (z ≫ r ≫ p))) :
    (∀ d, affineDimensionStratum P d =
      pointedAnisotropicDeltaStratum (r ≫ p) (deltaAtPoint A Δ) d) ∧
    IsDeltaRegular P ∧
    ∀ (Z : Set S) (d : ℕ), HasMinimumAffineDimension P Z d → (d : ℕ∞) ≤ schemeCodim Z := by
  have hs := SmoothOfRelativeDimension.smooth n P.X.hom
  have eq (x : S) : HasAffineDimensionAt P x (deltaAtPoint A Δ (p (r x))) := by
    let K := AlgebraicClosure (S.residueField x)
    let z := geometricPoint S x
    obtain ⟨a, ha⟩ := hr K z
    have hz : z (IsLocalRing.closedPoint K) = x :=
      Scheme.fromSpecResidueField_apply x _
    rw [← deltaAtPoint_closedPoint Δ hinv K (z ≫ r ≫ p)] at ha
    change HasChevalleyRanks _ a (deltaAtPoint A Δ (p (r (z (IsLocalRing.closedPoint K))))) at ha
    rw [hz] at ha
    exact affineDimension_of_ranks P hs x ha
  have hlevels (d : ℕ) : affineDimensionStratum P d =
      pointedAnisotropicDeltaStratum (r ≫ p) (deltaAtPoint A Δ) d := by
    ext x
    change HasAffineDimensionAt P x d ↔ deltaAtPoint A Δ (p (r x)) = d
    exact ⟨fun hd => (affineDimensionAt S P n hn).1 x |>.unique (eq x) hd,
      fun hd => hd ▸ eq x⟩
  have hreg : IsDeltaRegular P := by
    intro d
    rw [hlevels]
    by_cases hd : d ∈ deficientLevels p Δ
    · refine le_iInf₂ fun x hx => ?_
      have hlt := (h (r x)).mp (hV ⟨x, rfl⟩) d hd
      exact (hlt.ne hx).elim
    · exact (le_of_not_gt hd).trans ((flatCodimension S B r).2
        (pointedAnisotropicDeltaStratum p (deltaAtPoint A Δ) d) _ (fun _ hx => hx))
  exact ⟨hlevels, hreg, fun _ _ => hreg.minimum_le_codim hn⟩

end

/-- The codimension criterion on a single chart. -/
theorem goodOpenCriterion : GoodOpenCriterion.{u} := by
  intro B A p Δ
  constructor
  · intro hc
    obtain ⟨V, hV⟩ := goodOpen p Δ hc
    refine ⟨V, hV, ?_⟩
    intro W hW
    exact SetLike.ext fun x => (hW x).trans (hV x).symm
  · intro V hV
    exact ⟨fun _ => hV.at_first, fun _ => hV.contains,
      fun hi _ r _ hr P n hn => hV.regular hi r hr P n hn⟩

attribute [local instance] finite_weylGroup

local instance goodSmoothCurve {k : Type u} [Field k] {X : Over (Spec (.of k))}
    [SmoothOfRelativeDimension 1 X.hom] : Smooth X.hom :=
  SmoothOfRelativeDimension.smooth 1 X.hom

/-- In large degree the good open contains every level in the prescribed range. -/
theorem pointedGoodEscape : PointedGoodEscape.{u,v,w,z} := by
  intro k _ _ X _ _ _ hx G _ pin hg I _ M N _ _ _ _ _ _ R _ i Θ _ _ τ α hα
    U δ E W P _ _ _ s hs b
  obtain ⟨n, hn⟩ := pointedEscape k X G pin hg i hα U E W P s (W.deckSections s hs) hs
    (W.deckSections_frame s hs) (W.deckSections_coord s hs) b
  refine ⟨n, ?_⟩
  intro D hD hd C π rs σ hπ A _ _ e a B Δ
  have hg' : GoodCharacteristic k (pin.base.map i) := by
    rwa [GoodCharacteristic, coxeterBound_map]
  obtain ⟨_, _, _, _⟩ := toralTwistCover k R _ hg' X.hom τ α U
  have : IsFinite π.left := twistedMap_finite E.cover_equivariant D
  have : Flat π.left := twistedMap_flat E.cover_equivariant D
  have : Surjective π.left := twistedMap_surjective E.cover_equivariant D
  have : Etale (π.left ∣_ rs) := E.twistedCover_etale D
  have := W.finite
  have := W.etale
  have hW := (weylOrderUnit k I M N R _ hg').2
  obtain ⟨hinv, loci⟩ := cameralDeltaLoci k X hx A _ _ π rs W.group σ hπ a R.weylGroup Θ
    (weylAction α) P (W.deckSections s hs) M (deckCharacterAction α) hW.ne_zero
    (W.deckSections_isSplitting s hs).deck_free
  refine ⟨hinv, ?_⟩
  intro x Q p
  have hl := (loci Q.toScheme p).1
  obtain ⟨V, hV⟩ := lociGoodOpen (p := p) (Δ := Δ) hl
  have he := hn D hD hd A e σ hπ (fun _ => W.twistedAction_chart E D) x Q
  exact ⟨hl, V, hV, hV.contains he.2⟩

theorem pointedGoodOpen : PointedGoodOpenStatement.{u,v,w,z} :=
  ⟨goodOpenCriterion, pointedGoodEscape⟩

end Langlands.Ngo.Hitchin
