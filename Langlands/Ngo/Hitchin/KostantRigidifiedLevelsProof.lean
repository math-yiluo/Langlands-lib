import Langlands.Ngo.Hitchin.KostantRigidifiedLevels
import Langlands.Ngo.Hitchin.KostantPointedDefectProof
import Langlands.Ngo.Hitchin.PointedRigidifiedRanksProof
import Langlands.Ngo.Hitchin.PointedGoodOpenProof
import Langlands.AbelianScheme.AffineDimensionAtProof

/-! # Rigidified affine levels from the pointed defect and uniqueness of affine dimension -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
universe u v w
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer Langlands.GroupScheme.Lie
open Langlands.AlgebraicGeometry.Picard Langlands.AbelianScheme
open Langlands.AlgebraicGeometry Langlands.Ngo.Support

namespace Langlands.Ngo.Hitchin
attribute [local instance] finite_weylGroup

/-- Restrict to a geometric point and transport the actual fibre to the original
parameter with its projected regular mark. -/
private theorem transportedLevels {k₀ : Type u} [Field k₀] {B : Scheme.{u}}
    {X₀ A₀ : Over (Spec (.of k₀))} {X A : Over B}
    {C₀ : Over X₀.left} {C : Over X.left} {a₀ : Parameter X₀ C₀ A₀}
    {a : Parameter X C A} {p : C.left ⟶ C₀.left} {q : X.left ⟶ X₀.left}
    {s : A.left ⟶ A₀.left} {t : (family X A).left ⟶ (family X₀ A₀).left}
    (h : ComparesParameters a₀ a p s t) (hp : p ≫ C₀.hom = C.hom ≫ q)
    (J₀ : CommGroupScheme C₀.left) [IsAffineHom J₀.X.hom]
    (x : A ⟶ X) (rs₀ : C₀.left.Opens)
    (hx : Set.range (mark X x) ⊆ (regularOpen X (p ⁻¹ᵁ rs₀) a : Set _))
    (E : RigidifiedRepresentation X ((CommGroupScheme.baseChange p).obj J₀) a x)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (z : Spec (.of Ω) ⟶ A.left) (e n : ℕ)
    (hm : ComponentFrame.RegularFrameModels X₀ rs₀ J₀ (testParameter X₀ a₀ (Over.mk (z ≫ s))) e)
    (hl : ComponentFrame.RegularFrameLevel X₀ rs₀ J₀ (testParameter X₀ a₀ (Over.mk (z ≫ s))) e n) :
    ∀ d, (∃ a, HasChevalleyRanks ((CommGroupScheme.baseChange z).obj E.group) a (e + d)) ↔
      d = n := by
  have hy₀ := projectRegularMark h hp x (𝟙 _) rs₀ hx
  simp only [Category.id_comp] at hy₀
  obtain ⟨y, hy, hreg⟩ := hy₀
  let i : Over.mk (s ≫ A₀.hom) ⟶ A₀ := Over.homMk s rfl
  let y₀ := restrictedMark i y z
  obtain ⟨R, hR⟩ := rigidifiedParameterChange X _ a x E (Over.mk z)
  have hmark : y₀.left = (testProjection A (Over.mk z) ≫ x).left ≫ q := by
    change z ≫ y.left = (z ≫ x.left) ≫ q
    rw [hy, Category.assoc]
  obtain ⟨R₀, hR₀⟩ := rigidifiedCurveChange h hp J₀ z _ y₀ hmark R
  have hgroup : R₀.group = (CommGroupScheme.baseChange z).obj E.group := hR₀.trans hR
  obtain ⟨P, _, _⟩ := (hl.1 n).mp rfl
  intro d
  rw [← hgroup]
  exact (((hm y₀ (hreg Ω z)).2.2 P R₀).2.2 d).symm.trans ((hl.1 d).symm.trans eq_comm)

/-- The same relative component may be used to compare any two affine
rank witnesses. No relative dimension bound is needed. -/
private theorem uniqueAt {S : Scheme.{u}} {G : CommGroupScheme S} {s : S} {d e : ℕ}
    (hd : HasAffineDimensionAt G s d) (he : HasAffineDimensionAt G s e) : d = e := by
  obtain ⟨H, i, hi, h⟩ := hd
  exact (chevalleyQuotientUniqueness _ _).2 d e h ((hasAffineDimensionAt_iff_of_component hi s e).mp he)

private theorem pullbackLevels {S : Scheme.{u}} (G : CommGroupScheme S) (hs : Smooth G.X.hom)
    (e : ℕ) (δ : S → ℕ) {T : Scheme.{u}} (v : T ⟶ S)
    (h : ∀ t : T, ∃ a, HasChevalleyRanks
      ((CommGroupScheme.baseChange (geometricPoint S (v t))).obj G) a (e + δ (v t))) :
    let G' := (CommGroupScheme.baseChange v).obj G
    (∀ t : T, ∀ d : ℕ, HasAffineDimensionAt G' t d ↔ d = e + δ (v t)) ∧
    ∀ n : ℕ, affineDimensionStratum G' (e + n) = {t | δ (v t) = n} := by
  intro G'
  have atPoint (t : T) (d : ℕ) : HasAffineDimensionAt G' t d ↔ d = e + δ (v t) := by
    obtain ⟨a, ha⟩ := h t
    have he := HasAffineDimensionAt.baseChange v t hs (affineDimension_of_ranks G hs (v t) ha)
    exact ⟨fun hd => uniqueAt hd he, fun h => h.symm ▸ he⟩
  refine ⟨atPoint, ?_⟩
  intro n
  ext t
  change HasAffineDimensionAt G' t (e + n) ↔ δ (v t) = n
  rw [atPoint, Nat.add_left_cancel_iff, eq_comm]

theorem kostantRigidifiedLevels : KostantRigidifiedLevelsStatement.{u,v,w} := by
  intro prem proper k₀ _ X₀ _ _ _ D M _ _ _ I _ N _ _ _ R _ G _ pin eR hgood Θ _ _ τ α ha
  obtain ⟨P₀, hfP, heP, hsP, s, hs, U, W, B, V, V', V'', χ, ε, K, j, C, hK⟩ :=
    kostantPointedDefect k₀ X₀ D R G pin eR hgood τ α ha
  refine ⟨P₀, hfP, heP, hsP, s, hs, U, W, B, V, V', V'', χ, ε, K, j, C, ?_⟩
  intro E C₀ rs₀ π₀ Z₀ σ₀ Jc σc hc J₀
  obtain ⟨ev, hev, hr, he, A₀, e₀, hA, hq, hsm, haf, hK⟩ := hK
  refine ⟨ev, hev, hr, he, A₀, e₀, hA, hq, hsm, haf, ?_⟩
  intro k _ _ b X _ _ hx q h A C' p rs a π σ P Z a₀ Δ₀
  have : Smooth X₀.hom := SmoothOfRelativeDimension.smooth 1 X₀.hom
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  obtain ⟨hπ, l, hl, Y, m, V₁, hV, hmark⟩ := hK k b X hx q h
  refine ⟨hπ, l, hl, Y, m, V₁, hV, ?_⟩
  intro x g
  obtain ⟨hstr, hlift, hS⟩ := hmark x
  refine ⟨hstr, hlift, ?_⟩
  intro S
  obtain ⟨δ, hδ, hL⟩ := hS S
  refine ⟨δ, hδ, ?_⟩
  intro r hr'
  obtain ⟨huniq, hpoint⟩ := hL r hr'
  refine ⟨huniq, ?_⟩
  intro L hmono Z' J e valid E'
  let i := (Over.mapPullbackAdj b).counit.app A₀
  have hi : ComparesParameters a₀ a p i.left (changedFamilyMap h i) := by
    dsimp only [a]
    rw [evaluation_changeRepresentation]
    exact changedParameter_compares h i a₀
  obtain ⟨u₀, ⟨-, hu₀, -⟩, -⟩ := pointedCentralizerComparison _ _ X₀ X A₀ A C₀ _ C'
    a₀ a p _ _ hi rs₀ rs l hl.w π x
  have hp : p ≫ C₀.hom = C'.hom ≫ q := pullback.condition
  suffices hgeo : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (z : Spec (.of Ω) ⟶ Z'.left),
      let y := z (IsLocalRing.closedPoint Ω)
      let b₀ := z ≫ forgetToRegular X rs a π (fixedMark X x A) ≫ l
      let n := δ (S.strata.label y)
      n = Δ₀ Ω b₀ ∧ (valid Ω y →
        (∀ d, HasPicardAffineRank (testCurve X₀ (regularBase X₀ rs₀ a₀) (Over.mk b₀))
          (testCentralizer X₀ J₀ (regularParameter X₀ rs₀ a₀) (Over.mk b₀)) d ↔ d = n) ∧
        ∀ d, (∃ a, HasChevalleyRanks ((CommGroupScheme.baseChange z).obj E'.group) a (e + d)) ↔
          d = n) by
    refine ⟨hgeo, ?_⟩
    intro T v hv
    refine pullbackLevels E'.group E'.smooth e (fun y => δ (S.strata.label y)) v ?_
    intro t
    let Ω := AlgebraicClosure (Z'.left.residueField (v t))
    let z := geometricPoint Z'.left (v t)
    have hz : z (IsLocalRing.closedPoint Ω) = v t := Scheme.fromSpecResidueField_apply (v t) _
    have ht := (hgeo Ω z).2
    rw [hz] at ht
    exact ((ht (hv t)).2 _).mpr rfl
  intro Ω _ _ z y b₀ n
  obtain ⟨hval, _, _, A₁, Fr, G₁, _, _, E₁, hE⟩ := hpoint L hmono Ω z
  refine ⟨hval, ?_⟩
  rintro ⟨I', hi', hf, b', hfin, hur⟩
  obtain ⟨hm, hlevel⟩ := (hE b').2.2.2.2.2 hfin hur
  have hl' := hlevel prem proper
  exact ⟨fun d => (hl'.1 d).symm.trans eq_comm, transportedLevels hu₀ hp J₀
    (fixedMark X x Z') rs₀ (MarkedSplitCameralProof.pointed_value X rs a π x).2 E' z e n hm hl'⟩

end Langlands.Ngo.Hitchin
