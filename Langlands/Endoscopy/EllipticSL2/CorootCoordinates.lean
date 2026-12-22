import Langlands.Endoscopy.TransferFactor.QuadraticSplittingProduct
import Langlands.Endoscopy.EllipticSL2.SplittingValue
import Langlands.GroupScheme.Torus.WeightBaseChange

/-! # The splitting presentation from a diagonal coroot and upper root maps -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Langlands.Endoscopy.EllipticSL2

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality TransferFactor
open Data.SL2EllipticTorus Matrix.SpecialLinearGroup
open scoped _root_.CategoryTheory.MonObj Classical MatrixGroups QuadraticAlgebra

variable {F K : Type} [Field F] [Field K] [Algebra F K]

local notation "A" => CommRingCat.of F
local notation "R" => CommAlgCat.of F K
local notation "Y" => Over.mk (𝟙 (Spec (CommRingCat.of K)))
local notation "bc" => algebraBaseMap F K

section Points

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Z : CommGroupScheme (Spec (CommRingCat.of F))} (incl : Z.toGrp ⟶ G)
  (pin : GaloisPinningData F K G)
  (h : affinePoints G (CommAlgCat.of F K))
  (e : pin.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj Z)

/-- The coroot of the pinning evaluated on a unit, with the identity test object. -/
def pinnedCorootPoint (j : pin.rootIndex) (v : Kˣ) : Y ⟶ pin.toSplitPinning.torus.toGrp.X :=
  (Langlands.AlgebraicGeometry.PointTopology.ringTestSelfIso K).inv ≫
    (Gm.algebraPointsEquiv («R» := CommRingCat.of K) K).symm v ≫
    (CommGroupScheme.groupHom (pin.toSplitPinning.rootDatum.coroot j)).hom.hom

/-- Evaluating the transported coroot commutes with the conjugation identifying the tori. -/
theorem transportedCorootPoint_conjugate (hc : IsConjugatingIso pin incl h e)
    (j : pin.rootIndex) (v : Kˣ) :
    affinePointsTarget Z.toGrp incl R (transportedCorootPoint pin e j v) =
      h * basePoints F K G (pinnedCorootPoint pin j v ≫ pin.toSplitPinning.inclusion.hom.hom) *
        h⁻¹ := by
  rw [← hc (pinnedCorootPoint pin j v)]
  let z := (Gm.algebraPointsEquiv («R» := CommRingCat.of K) K).symm v
  let test := Langlands.AlgebraicGeometry.PointTopology.ringTestSelfIso K
  change Lie.affineBaseChangeEquiv F K Z.toGrp K
      (z ≫ (CommGroupScheme.groupHom (pin.toSplitPinning.rootDatum.coroot j ≫ e.hom)).hom.hom) ≫
      incl.hom.hom =
    Lie.affineBaseChangeEquiv F K G K
      (test.hom ≫ (test.inv ≫ z ≫
        (CommGroupScheme.groupHom (pin.toSplitPinning.rootDatum.coroot j)).hom.hom) ≫
          (CommGroupScheme.groupHom e.hom ≫ (GroupScheme.baseChange bc).map incl).hom.hom)
  rw [← Lie.affineBaseChangeEquiv_target]
  change Lie.affineBaseChangeEquiv F K G K
      ((z ≫ (CommGroupScheme.groupHom (pin.toSplitPinning.rootDatum.coroot j)).hom.hom ≫
        (CommGroupScheme.groupHom e.hom).hom.hom) ≫ _) =
    Lie.affineBaseChangeEquiv F K G K
      (test.hom ≫ (test.inv ≫ z ≫
        (CommGroupScheme.groupHom (pin.toSplitPinning.rootDatum.coroot j)).hom.hom) ≫
          (CommGroupScheme.groupHom e.hom).hom.hom ≫
            ((GroupScheme.baseChange bc).map incl).hom.hom)
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

theorem simple_tits (a : pin.toSplitPinning.base.support)
    {n : Y ⟶ ((GroupScheme.baseChange bc).obj G).X}
    (hn : IsSimpleTitsElement pin.toSplitPinning a n) :
    IsTitsElement pin.toSplitPinning (simpleReflection pin.toSplitPinning a) n := by
  refine ⟨[a], [n], by simp, ?_, .cons hn .nil, by simp⟩
  rintro (_ | ⟨b, l⟩) he
  · have hw : (1 : pin.toSplitPinning.rootDatum.weylGroup) =
        simpleReflection pin.toSplitPinning a := he
    have he' := congrArg (fun w : pin.toSplitPinning.rootDatum.weylGroup =>
      w.val.indexEquiv a) hw
    exact False.elim (pin.toSplitPinning.rootDatum.ne_neg a he')
  · simp

variable (M : affinePoints G (CommAlgCat.of F K) →* SL(2, K))
  (t : Fˣ) (a : pin.toSplitPinning.base.support)

local notation "p" => pin.toSplitPinning
local notation "b" => basePoints F K G
local notation "tK" => algebraMap F K t

/-- The coroot is diagonal. The upper root homomorphism is normalized by the pinning,
and the lower one has the opposite weight. Their three-term product normalizes the
torus. Only the two values entering the Tits representative are specified. -/
def HasUpperRootMaps : Prop :=
  (∀ v : Kˣ, M (b (pinnedCorootPoint pin a.val v ≫ (p).inclusion.hom.hom)) =
    diag2 (v : K) v.ne_zero) ∧
  ∃ x y : AdditiveGroup K ⟶ (GroupScheme.baseChange bc).obj G,
    IsNormalizedRootHom (p).inclusion ((p).rootDatum.root a) (pinnedRootVector (p) a) x ∧
    VectorGroup.IsTorusEquivariant (p).inclusion y (-(p).rootDatum.root a) ∧
    (M (b (rootPoint x 1))).val = !![1, tK; 0, 1] ∧
    (M (b (rootPoint y (-1)))).val = !![1, 0; -(tK)⁻¹, 1] ∧
    ∃ w : (p).torus ≅ (p).torus, IsNormalizingPoint (p).inclusion
      (rootPoint x 1 * rootPoint y (-1) * rootPoint x 1) w

variable [CharZero K] {d : F} [Fact (¬ IsSquare d)] (τ : Extension d →ₐ[F] K)

local notation "u" => τ ω
local notation "g" => eigenbasis (u) (eval_omega_ne_zero τ)

theorem isUpperPinning_of_rootMaps (hc : IsConjugatingIso pin incl h e) (hb : M h = g)
    (hr : HasUpperRootMaps pin M t a) : IsUpperPinning τ incl M t pin h e := by
  obtain ⟨hd, x, y, hx, hy, hx', hy', hn⟩ := hr
  let n := rootPoint x 1 * rootPoint y (-1) * rootPoint x 1
  have hs : IsSimpleTitsElement (p) a n := ⟨x, y, hx, hy, rfl, hn⟩
  refine ⟨hc, hb, fun v => ⟨_, hd v⟩, _, n, simple_tits pin a hs, ?_⟩
  apply Subtype.ext
  unfold n
  simp only [map_mul, coe_mul, hx', hy', tits_val]

variable [CharZero F] [IsSepClosure F K]

/-- A single value of the `a`-data determines the inversion-set coordinates. -/
theorem hasSplittingCoordinates_of_coroot (s : Fˣ) (i : Z ≅ schemeTorus d)
    (α : splitCharacters F K Z → Kˣ) (hc : IsConjugatingIso pin incl h e) (hb : M h = g)
    (hd : ∀ v : Kˣ, M (b (pinnedCorootPoint pin a.val v ≫ (p).inclusion.hom.hom)) =
      diag2 (v : K) v.ne_zero)
    (ha : (α (transportedRoot pin e a.val) : K) = 2 * (u) * algebraMap F K s) :
    HasSplittingCoordinates τ incl M s pin e α := by
  intro σ
  have hj := RootPairing.Base.isPos_of_mem_support («b» := (p).base) a.property
  rw [splittingTorusPart_quadratic pin e
    (Algebra.IsQuadraticExtension.finrank_eq_two F (Extension d)) τ i α a.val hj σ]
  by_cases hs : σ (u) = u
  · rw [ite_eq_left ((fixes_embedding_iff τ σ).mpr hs), ite_eq_left hs, map_one, map_one,
      one_mul, mul_one]
  · rw [ite_eq_right (mt (fixes_embedding_iff τ σ).mp hs), ite_eq_right hs,
      transportedCorootPoint_conjugate incl pin h e hc, map_mul, map_mul, map_inv,
      hb, hd, inv_mul_cancel_right]
    congr 2

end Points

variable [CharZero F] [CharZero K] [IsSepClosure F K] {d : F} [Fact (¬ IsSquare d)]
  (τ : Extension d →ₐ[F] K)

local notation "ch" => ellipticChoice F d
local notation "T" => AlgebraicFundamentalGroup.Choice.scTorus (ch)
local notation "C" => AlgebraicFundamentalGroup.Choice.cover (ch)
local notation "g" => eigenbasis (τ ω) (eval_omega_ne_zero τ)

attribute [local instance] coverAffine coverSmooth

/-- The projection from the preimage torus to the multiplication torus is an
isomorphism of commutative group schemes. -/
def ellipticProjectionIso (D : F) [Fact (¬ IsSquare D)] :
    (ellipticChoice F D).scTorus ≅ schemeTorus D :=
  let i := scProjectionIso F (ellipticChoice F D) (SpecialLinear.isSimplyConnected (Fin 2) F)
  { hom := Additive.ofMul i.hom
    inv := Additive.ofMul i.inv
    hom_inv_id := congrArg Additive.ofMul i.hom_inv_id
    inv_hom_id := congrArg Additive.ofMul i.inv_hom_id }

local notation "c" => characterLattice.congr
  (Functor.mapIso (CommGroupScheme.baseChange bc) (ellipticProjectionIso d))

/-- Upper root maps, the ordered eigenbasis and the positive `a`-value suffice for
the splitting presentation used in the transfer-factor comparison. -/
theorem isSplittingPresentation_of_rootMaps (s t : Fˣ) (pin : GaloisPinningData F K (C))
    (aData : splitCharacters F K (ch).torus → Kˣ)
    (hr : IsRationalSplitting pin)
    (ha : IsADatum (characterLattice.galoisRepresentation F K (ch).torus)
      (rootFinset K (ch).inclusion) aData)
    (h : affinePoints (C) R)
    (e : pin.toSplitPinning.torus ≅ (CommGroupScheme.baseChange bc).obj (T))
    (a : pin.toSplitPinning.base.support)
    (hc : IsConjugatingIso pin (ch).scInclusion h e)
    (hb : coverMatrix d K h = g)
    (hm : HasUpperRootMaps pin (coverMatrix d K) t a)
    (hv : (aData (c (transportedRoot pin e a.val)) : K) = 2 * τ ω * algebraMap F K s) :
    IsSplittingPresentation τ s t pin aData := by
  refine ⟨hr, ha, h, e, aData ∘ (c), ?_, ?_, ?_⟩
  · intro α _
    exact congrArg aData ((c).apply_symm_apply α)
  · exact isUpperPinning_of_rootMaps _ pin h e _ t a τ hc hb hm
  · exact hasSplittingCoordinates_of_coroot _ pin h e _ a τ s (ellipticProjectionIso d)
      _ hc hb hm.1 hv

end Langlands.Endoscopy.EllipticSL2
