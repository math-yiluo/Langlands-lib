import Langlands.Endoscopy.Weighted.FacetChartCorootStatement
import Langlands.Endoscopy.Weighted.FacetGeometricPieces
import Langlands.Endoscopy.Weighted.FacetWeightImageProof
import Langlands.Endoscopy.Weighted.FacetCharacter
import Langlands.Endoscopy.Weighted.LeviHeightProof
import Langlands.Endoscopy.TransferFactor.ChoiceCentralizerProof
import Langlands.GroupScheme.Torus.EquivariantCharacterValueDescent
import Langlands.GroupScheme.Rational.TorusNormalizer
import Langlands.GroupScheme.Rational.PointContainmentFromDensity
import Langlands.GroupScheme.Reductive.RootDatumWeylProof
import Langlands.AlgebraicGeometry.PointTopology.SmoothSeparablyClosedDensity
import Langlands.LocalField.ValuativeInfinite

/-! # Coroots under the transport data of a realized chart

For a chart `C` realizing transport data `t`, the weight `t.weight τ` of every tame
operator carries the coroot of a root `a` to the coroot of `t.index τ a`: it is the
composite of the ordinary Galois action of a realizer `σ` on the root datum of the
pinned torus with a Weyl element, read in the Levi coordinates of the chart. The Weyl
element comes from the geometric point `g⁻¹ σ(g)` of the conjugator `g`, which
normalizes the pinned torus on geometric points; density of the geometric points of the
split torus turns this into a normalizing point of the torus inclusion. -/

noncomputable section

universe i x y r u

open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme Langlands.Ngo
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.Facet

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

open Nonstandard EquivariantCharacterValueDescent
open scoped GeometricLie

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B}

local notation "K" => SeparableClosure F

attribute [local instance] affineBaseChange

namespace Chart

/-- The Galois conjugate of an embedded torus point is the embedded inverse conjugate. -/
theorem galois_torusPoint (C : Chart R P) (σ : Gal(K/F))
    (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
    Lie.affineBaseChangeEquiv F K C.G K
        (inverseConjugate F K C.p.torus σ⁻¹ h ≫ C.p.toSplitPinning.inclusion.hom.hom) =
      σ • Lie.affineBaseChangeEquiv F K C.G K (h ≫ C.p.toSplitPinning.inclusion.hom.hom) := by
  refine (Lie.affineBaseChangeEquiv_target F K C.p.inclusion
    (inverseConjugate F K C.p.torus σ⁻¹ h)).trans ?_
  refine Eq.trans ?_ (congrArg (GaloisPoint.conjugate F K C.G σ)
    (Lie.affineBaseChangeEquiv_target F K C.p.inclusion h)).symm
  refine (congrArg (fun v => v ≫ C.p.inclusion.hom.hom)
    (affineBaseChangeEquiv_inverseConjugate F K C.p.torus σ⁻¹ h)).trans ?_
  exact (DFunLike.congr_fun
    (GroupScheme.affinePointsTarget_naturality C.p.torus.toGrp C.p.inclusion
      (CommAlgCat.ofHom σ.toAlgHom))
    (Lie.affineBaseChangeEquiv F K C.p.torus.toGrp K h)).symm

/-- The embedded torus points determine the torus points. -/
theorem torusPoint_injective (C : Chart R P)
    {h₁ h₂ : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    (e : Lie.affineBaseChangeEquiv F K C.G K (h₁ ≫ C.p.toSplitPinning.inclusion.hom.hom) =
      Lie.affineBaseChangeEquiv F K C.G K (h₂ ≫ C.p.toSplitPinning.inclusion.hom.hom)) :
    h₁ = h₂ := by
  have : Mono C.p.toSplitPinning.inclusion.hom.hom := C.p.isMaximalTorus.2.1.mono_overHom
  exact (cancel_mono _).mp ((Lie.affineBaseChangeEquiv F K C.G K).injective e)

/-- Base points of the torus, embedded, are the embedded geometric torus points. -/
theorem basePoints_torus (C : Chart R P)
    (s : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ C.p.toSplitPinning.torus.toGrp.X) :
    TransferFactor.basePoints F K C.G (s ≫ C.p.toSplitPinning.inclusion.hom.hom) =
      Lie.affineBaseChangeEquiv F K C.G K
        (((ringTestSelfIso K).hom ≫ s) ≫ C.p.toSplitPinning.inclusion.hom.hom) := by
  rw [TransferFactor.basePoints_apply, Category.assoc]

/-- A geometric point conjugating the embedded geometric torus points into themselves,
together with its inverse, gives a normalizing base point of the torus inclusion. The
containment on geometric points spreads to every test scheme because the geometric
points of the split torus are dense. -/
theorem mem_normalizerPoints (C : Chart R P) (c : GeometricLie.Points K C.G)
    (h₁ : ∀ h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K,
      ∃ h' : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K,
        c * Lie.affineBaseChangeEquiv F K C.G K (h ≫ C.p.toSplitPinning.inclusion.hom.hom) *
            c⁻¹ =
          Lie.affineBaseChangeEquiv F K C.G K (h' ≫ C.p.toSplitPinning.inclusion.hom.hom))
    (h₂ : ∀ h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K,
      ∃ h' : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K,
        c⁻¹ * Lie.affineBaseChangeEquiv F K C.G K (h ≫ C.p.toSplitPinning.inclusion.hom.hom) *
            c =
          Lie.affineBaseChangeEquiv F K C.G K (h' ≫ C.p.toSplitPinning.inclusion.hom.hom)) :
    (TransferFactor.basePoints F K C.G).symm c ∈
      normalizerPoints C.p.toSplitPinning.inclusion := by
  have hcl : IsClosedImmersion C.p.toSplitPinning.inclusion.hom.hom.left :=
    C.p.isMaximalTorus.2.1
  have : Mono C.p.toSplitPinning.inclusion.hom.hom.left := inferInstance
  have : Smooth C.p.toSplitPinning.torus.toGrp.X.hom := C.p.isSplitTorus.smooth
  have : IsReduced C.p.toSplitPinning.torus.toGrp.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _
      C.p.toSplitPinning.torus.toGrp.X.hom
  have hdense : HasDenseRationalPoints K C.p.toSplitPinning.torus.toGrp.X :=
    hasDenseRationalPoints_of_smooth_of_isSepClosed K _
  have hrange : ∀ n : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
      ((GroupScheme.baseChange (algebraBaseMap F K)).obj C.G).X,
      (∀ h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K,
        ∃ h' : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K,
          TransferFactor.basePoints F K C.G n *
              Lie.affineBaseChangeEquiv F K C.G K (h ≫ C.p.toSplitPinning.inclusion.hom.hom) *
              (TransferFactor.basePoints F K C.G n)⁻¹ =
            Lie.affineBaseChangeEquiv F K C.G K (h' ≫ C.p.toSplitPinning.inclusion.hom.hom)) →
      ∀ (V : Over (Spec (CommRingCat.of K))) (s : V ⟶ C.p.toSplitPinning.torus.toGrp.X),
        ∃ s' : V ⟶ C.p.toSplitPinning.torus.toGrp.X,
          ((GroupScheme.baseChange (algebraBaseMap F K)).obj C.G).constantPoint n V *
              (s ≫ C.p.toSplitPinning.inclusion.hom.hom) *
              (((GroupScheme.baseChange (algebraBaseMap F K)).obj C.G).constantPoint n V)⁻¹ =
            s' ≫ C.p.toSplitPinning.inclusion.hom.hom := by
    intro n hn V s
    have hle : SubgroupFunctor.range (C.p.toSplitPinning.inclusion ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj C.G).innerIso n).hom) ≤
        SubgroupFunctor.range C.p.toSplitPinning.inclusion := by
      apply SubgroupFunctor.range_le_of_dense_rationalPoints hdense C.p.isMaximalTorus.2.1
      intro x hx
      obtain ⟨s₀, rfl⟩ := SubgroupFunctor.mem_range.mp hx
      rw [SubgroupFunctor.mem_range]
      obtain ⟨h', e⟩ := hn ((ringTestSelfIso K).hom ≫ s₀)
      refine ⟨(ringTestSelfIso K).inv ≫ h', ?_⟩
      apply (TransferFactor.basePoints F K C.G).injective
      have hs : s₀ ≫ (C.p.toSplitPinning.inclusion ≫
          (((GroupScheme.baseChange (algebraBaseMap F K)).obj C.G).innerIso n).hom).hom.hom =
          n * (s₀ ≫ C.p.toSplitPinning.inclusion.hom.hom) * n⁻¹ := by
        rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_self]
      have hl : TransferFactor.basePoints F K C.G
          (((ringTestSelfIso K).inv ≫ h') ≫ C.p.toSplitPinning.inclusion.hom.hom) =
          Lie.affineBaseChangeEquiv F K C.G K (h' ≫ C.p.toSplitPinning.inclusion.hom.hom) := by
        rw [basePoints_torus]
        simp only [Iso.hom_inv_id_assoc]
      refine hl.trans ?_
      rw [hs, map_mul, map_mul, map_inv, basePoints_torus, ← e]
    obtain ⟨s', hs'⟩ := SubgroupFunctor.mem_range.mp (hle V (SubgroupFunctor.mem_range.mpr ⟨s, rfl⟩))
    refine ⟨s', ?_⟩
    rw [hs', Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom]
  apply torusNormalizer_le_normalizerPoints C.p.toSplitPinning.inclusion
  rw [mem_torusNormalizer]
  intro V a s
  rw [comp_eq_constantPoint a]
  refine ⟨hrange _ (by simpa only [MulEquiv.apply_symm_apply] using h₁) V s, ?_⟩
  obtain ⟨s', hs'⟩ := hrange ((TransferFactor.basePoints F K C.G).symm c)⁻¹
    (by simpa only [map_inv, MulEquiv.apply_symm_apply, inv_inv] using h₂) V s
  refine ⟨s', ?_⟩
  rw [constantPoint_inv, inv_inv] at hs'
  exact hs'

/-- A normalizing base point conjugates the embedded geometric torus points through the
automorphism of the torus by which it normalizes. -/
theorem conj_normalizing (C : Chart R P)
    {n : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
      ((GroupScheme.baseChange (algebraBaseMap F K)).obj C.G).X}
    {σ : C.p.toSplitPinning.torus ≅ C.p.toSplitPinning.torus}
    (hn : IsNormalizingPoint C.p.toSplitPinning.inclusion n σ)
    (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
    TransferFactor.basePoints F K C.G n *
        Lie.affineBaseChangeEquiv F K C.G K (h ≫ C.p.toSplitPinning.inclusion.hom.hom) *
        (TransferFactor.basePoints F K C.G n)⁻¹ =
      Lie.affineBaseChangeEquiv F K C.G K
        ((h ≫ (CommGroupScheme.groupHom σ.hom).hom.hom) ≫
          C.p.toSplitPinning.inclusion.hom.hom) := by
  have e := hn.conj_comp (Over.mk (𝟙 _)) ((ringTestSelfIso K).inv ≫ h)
  rw [constantPoint_self] at e
  have e' := congrArg (TransferFactor.basePoints F K C.G) e
  rw [map_mul, map_mul, map_inv, basePoints_torus, basePoints_torus,
    Iso.hom_inv_id_assoc] at e'
  rw [e']
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- A normalizing base point of the pinned torus acts on characters through an element of
the Weyl group of the root datum. -/
theorem exists_weyl (C : Chart R P) (n : normalizerPoints C.p.toSplitPinning.inclusion) :
    ∃ w ∈ C.p.toSplitPinning.rootDatum.weylGroup, ∀ χ : characterLattice C.p.toSplitPinning.torus,
      w.weightEquiv χ = (normalizingAut C.p.toSplitPinning.inclusion n).inv ≫ χ := by
  let p := C.p.toSplitPinning
  let : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
  have himage := (Langlands.GroupScheme.weylGroup K _ p.isConnectedReductive p.torus
    p.isSplitTorus p.inclusion p.isMaximalTorus p.rootIndex p.rootDatum p.isRootDatum).1
  have hmem : weylAction p.inclusion n ∈ weylImage p.inclusion := ⟨n, rfl⟩
  rw [himage] at hmem
  obtain ⟨w, hw, he⟩ := Subgroup.mem_map.mp hmem
  exact ⟨w, hw, fun χ => DFunLike.congr_fun he χ⟩

namespace Realizes

variable {C : Chart R P} {t : Transport R k}

/-- For every Galois element `σ`, the point `g⁻¹ σ(g)` conjugates the embedded geometric
torus points into themselves. -/
theorem conj_torusPoint (ht : C.Realizes t) (σ : Gal(K/F))
    (h₁ : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
    ∃ h' : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K,
      (C.g⁻¹ * σ • C.g) *
          Lie.affineBaseChangeEquiv F K C.G K (h₁ ≫ C.p.toSplitPinning.inclusion.hom.hom) *
          (C.g⁻¹ * σ • C.g)⁻¹ =
        Lie.affineBaseChangeEquiv F K C.G K (h' ≫ C.p.toSplitPinning.inclusion.hom.hom) := by
  obtain ⟨τ, hτ⟩ := WeightImage.exists_realizedBy B σ
  have e₁ : σ • Lie.affineBaseChangeEquiv F K C.G K
      (inverseConjugate F K C.p.torus σ⁻¹⁻¹ h₁ ≫ C.p.toSplitPinning.inclusion.hom.hom) =
        Lie.affineBaseChangeEquiv F K C.G K (h₁ ≫ C.p.toSplitPinning.inclusion.hom.hom) := by
    rw [C.galois_torusPoint σ⁻¹, smul_inv_smul]
  obtain ⟨h', eh', -⟩ := ht.torus τ σ hτ (inverseConjugate F K C.p.torus σ⁻¹⁻¹ h₁)
  refine ⟨h', ?_⟩
  unfold Chart.point at eh'
  rw [smul_mul', smul_mul', smul_inv', e₁] at eh'
  calc (C.g⁻¹ * σ • C.g) *
          Lie.affineBaseChangeEquiv F K C.G K (h₁ ≫ C.p.toSplitPinning.inclusion.hom.hom) *
          (C.g⁻¹ * σ • C.g)⁻¹
      = C.g⁻¹ * (σ • C.g *
          Lie.affineBaseChangeEquiv F K C.G K (h₁ ≫ C.p.toSplitPinning.inclusion.hom.hom) *
          (σ • C.g)⁻¹) * C.g := by group
    _ = C.g⁻¹ * (C.g *
          Lie.affineBaseChangeEquiv F K C.G K (h' ≫ C.p.toSplitPinning.inclusion.hom.hom) *
          C.g⁻¹) * C.g := by rw [eh']
    _ = Lie.affineBaseChangeEquiv F K C.G K (h' ≫ C.p.toSplitPinning.inclusion.hom.hom) := by
        group

/-- For every Galois element `σ`, the inverse of `g⁻¹ σ(g)` also conjugates the embedded
geometric torus points into themselves: it is the `σ`-conjugate of `g⁻¹ σ⁻¹(g)`. -/
theorem conj_inv_torusPoint (ht : C.Realizes t) (σ : Gal(K/F))
    (h₁ : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
    ∃ h' : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K,
      (C.g⁻¹ * σ • C.g)⁻¹ *
          Lie.affineBaseChangeEquiv F K C.G K (h₁ ≫ C.p.toSplitPinning.inclusion.hom.hom) *
          (C.g⁻¹ * σ • C.g) =
        Lie.affineBaseChangeEquiv F K C.G K (h' ≫ C.p.toSplitPinning.inclusion.hom.hom) := by
  have hc : (C.g⁻¹ * σ • C.g)⁻¹ = σ • (C.g⁻¹ * σ⁻¹ • C.g) := by
    rw [smul_mul', smul_inv', smul_inv_smul, mul_inv_rev, inv_inv]
  obtain ⟨h₂, e₂⟩ := ht.conj_torusPoint σ⁻¹ (inverseConjugate F K C.p.torus σ⁻¹⁻¹ h₁)
  refine ⟨inverseConjugate F K C.p.torus σ⁻¹ h₂, ?_⟩
  rw [C.galois_torusPoint σ, ← e₂, C.galois_torusPoint σ⁻¹]
  generalize C.g⁻¹ * σ⁻¹ • C.g = d at hc
  rw [smul_mul', smul_mul', smul_inv', smul_inv_smul, ← hc, inv_inv]

/-- In Levi coordinates, the weight of a tame operator is the ordinary Galois action of a
realizer on the root datum of the pinned torus, followed by an element of the Weyl group. -/
theorem exists_weyl_weight (ht : C.Realizes t) (τ : TameOperator k) :
    ∃ (σ : Gal(K/F)) (w : C.p.toSplitPinning.rootDatum.Aut),
      w ∈ C.p.toSplitPinning.rootDatum.weylGroup ∧ ∀ ψ : D.X,
        C.L.weight (t.weight τ ψ) = w.weightEquiv ((C.p.galoisAction σ).weightEquiv
          (C.L.weight ψ)) := by
  have : Infinite F := Langlands.LocalField.infinite_of_isNonarchimedeanLocalField F
  have : Infinite K := Infinite.of_injective (algebraMap F K) (algebraMap F K).injective
  obtain ⟨σ, hσ⟩ := WeightImage.exists_realizer B τ
  have hn := C.mem_normalizerPoints (C.g⁻¹ * σ • C.g) (ht.conj_torusPoint σ)
    (ht.conj_inv_torusPoint σ)
  let n : normalizerPoints C.p.toSplitPinning.inclusion := ⟨_, hn⟩
  obtain ⟨w, hwW, hw⟩ := C.exists_weyl n
  have hσ' := isNormalizingPoint_normalizingAut C.p.toSplitPinning.inclusion n
  generalize normalizingAut C.p.toSplitPinning.inclusion n = σ' at hw hσ'
  have hb : TransferFactor.basePoints F K C.G n.val = C.g⁻¹ * σ • C.g :=
    MulEquiv.apply_symm_apply _ _
  refine ⟨σ, w, hwW, fun ψ => ?_⟩
  have hψ : C.L.weight ψ = characterLattice.galoisRepresentation F K C.p.torus σ⁻¹
      (σ'.hom ≫ C.L.weight (t.weight τ ψ)) := by
    apply Chart.character_ext C.p.isSplitTorus
    intro h
    obtain ⟨h', eh', ch'⟩ := ht.torus τ σ hσ h
    have ch : σ (Lie.characterValue (C.L.weight ψ) h : K) =
        (Lie.characterValue (C.L.weight (t.weight τ ψ)) h' : K) := ch' ψ
    have e₃ : h' = inverseConjugate F K C.p.torus σ⁻¹ h ≫
        (CommGroupScheme.groupHom σ'.hom).hom.hom := by
      apply C.torusPoint_injective
      rw [← C.conj_normalizing hσ', hb, C.galois_torusPoint σ h]
      unfold Chart.point at eh'
      rw [smul_mul', smul_mul', smul_inv'] at eh'
      calc Lie.affineBaseChangeEquiv F K C.G K (h' ≫ C.p.toSplitPinning.inclusion.hom.hom)
          = C.g⁻¹ * (C.g *
              Lie.affineBaseChangeEquiv F K C.G K (h' ≫ C.p.toSplitPinning.inclusion.hom.hom) *
              C.g⁻¹) * C.g := by group
        _ = C.g⁻¹ * (σ • C.g * σ • Lie.affineBaseChangeEquiv F K C.G K
              (h ≫ C.p.toSplitPinning.inclusion.hom.hom) * (σ • C.g)⁻¹) * C.g := by
            rw [eh']
        _ = (C.g⁻¹ * σ • C.g) * σ • Lie.affineBaseChangeEquiv F K C.G K
              (h ≫ C.p.toSplitPinning.inclusion.hom.hom) * (C.g⁻¹ * σ • C.g)⁻¹ := by
            group
    subst e₃
    apply Units.ext
    apply σ.injective
    rw [ch, ← Lie.characterValue_comp, characterValue_inverseConjugate]
    rfl
  rw [hw, LeviHeightProof.galoisAction_weightEquiv, hψ, ← Module.End.mul_apply, ← map_mul,
    mul_inv_cancel, map_one, Module.End.one_apply, Iso.inv_hom_id_assoc]

/-- The weight of every tame operator carries the coroot of a root `a` to the coroot of
`t.index τ a`. -/
theorem coroot (ht : C.Realizes t) (τ : TameOperator k) (a : R) (χ : D.X) :
    D.datum.toLinearMap (t.weight τ χ) (D.datum.coroot (t.index τ a)) =
      D.datum.toLinearMap χ (D.datum.coroot a) := by
  obtain ⟨σ, w, -, hL⟩ := ht.exists_weyl_weight τ
  set g := C.p.galoisAction σ
  set j := C.L.index.symm (t.index τ a)
  set i₀ := C.L.index.symm a
  have hi₀ : C.L.index i₀ = a := C.L.index.apply_symm_apply a
  have hj : C.L.index j = t.index τ a := C.L.index.apply_symm_apply _
  have r₁ : ∀ (e : C.p.toSplitPinning.rootDatum.Aut) (l : C.p.toSplitPinning.rootIndex),
      e.weightEquiv (C.p.toSplitPinning.rootDatum.root l) =
        C.p.toSplitPinning.rootDatum.root (e.indexEquiv l) := fun e l =>
    RootPairing.Hom.root_weightMap_apply _ _ l e.toHom
  have hidx : w.indexEquiv (g.indexEquiv i₀) = j := by
    apply C.p.toSplitPinning.rootDatum.root.injective
    calc C.p.toSplitPinning.rootDatum.root (w.indexEquiv (g.indexEquiv i₀))
        = w.weightEquiv (g.weightEquiv (C.p.toSplitPinning.rootDatum.root i₀)) := by
          rw [r₁ g, r₁ w]
      _ = w.weightEquiv (g.weightEquiv (C.L.weight (D.datum.root (C.L.index i₀)))) := by
          rw [C.L.root i₀]
      _ = C.L.weight (t.weight τ (D.datum.root (C.L.index i₀))) := (hL _).symm
      _ = C.L.weight (D.datum.root (C.L.index j)) := by rw [hi₀, t.root τ a, hj]
      _ = C.p.toSplitPinning.rootDatum.root j := C.L.root j
  have lhs : D.datum.toLinearMap (t.weight τ χ) (D.datum.coroot (t.index τ a)) =
      C.p.toSplitPinning.rootDatum.toLinearMap (C.L.weight (t.weight τ χ))
        (C.p.toSplitPinning.rootDatum.coroot j) := by
    rw [C.L.pairing j, hj]
  have rhs : D.datum.toLinearMap χ (D.datum.coroot a) =
      C.p.toSplitPinning.rootDatum.toLinearMap (C.L.weight χ)
        (C.p.toSplitPinning.rootDatum.coroot i₀) := by
    rw [C.L.pairing i₀, hi₀]
  rw [lhs, rhs, hL χ, ← hidx]
  exact (RootPairing.Equiv.coroot'_weightEquiv w (g.indexEquiv i₀) _).trans
    (RootPairing.Equiv.coroot'_weightEquiv g i₀ _)

end Realizes

end Chart

/-- Proof of `ChartCorootStatement`: it is `Chart.Realizes.coroot`. -/
theorem chartCoroot : ChartCorootStatement.{i,x,y,r,u} :=
  fun ht τ a χ => ht.coroot τ a χ

end Langlands.Endoscopy.Weighted.Facet
