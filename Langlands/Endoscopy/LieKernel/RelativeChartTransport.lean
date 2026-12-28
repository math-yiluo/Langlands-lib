import Langlands.Endoscopy.LieKernel.OrdinaryImageIsometry
import Langlands.Endoscopy.LieKernel.TwistDifferential
import Langlands.Endoscopy.TransferFactor.TorusTransportFields
import Langlands.Endoscopy.TransferFactor.TorusTransportWeyl
import Langlands.Endoscopy.TransferFactor.DeltaIDeltaIIIOneTransportProof
import Langlands.GroupScheme.Lie.CommutingSemisimpleTorus

/-! # Comparison of regular centralizer charts -/

noncomputable section

namespace Langlands.Endoscopy.LieTrace

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open GroupScheme.Lie LocalDuality TransferFactor LieKernel HarmonicAnalysis
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "CBC" => CommGroupScheme.baseChange (algebraBaseMap F K)

private local instance {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] :
    IsAffineHom ((BC).obj M).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

/-- Two charts representing the same regular centralizer have canonically isomorphic tori,
and the isomorphism carries the specified Lie coordinate to the other. -/
theorem RegularChart.exists_iso {x : Space G} (X Y : RegularChart x) :
    ∃ φ : X.T ≅ Y.T, CommGroupScheme.groupHom φ.hom ≫ Y.i = X.i ∧
      targetMap (CommGroupScheme.groupHom φ.hom) F X.t = Y.t := by
  let φ := CommGroupScheme.isoOfGroupIso (X.represents.isoOfIsRepresentedBy Y.represents)
  have hφ : CommGroupScheme.groupHom φ.hom ≫ Y.i = X.i :=
    X.represents.isoOfIsRepresentedBy_hom_comp Y.represents
  refine ⟨φ, hφ, ?_⟩
  have : Mono Y.i.hom.hom := Y.represents.1
  have h : targetMap Y.i F (targetMap (CommGroupScheme.groupHom φ.hom) F X.t) =
      targetMap Y.i F Y.t := by
    rw [← targetMap_comp_apply, hφ, X.point, Y.point]
  apply Subtype.ext
  exact (cancel_mono Y.i.hom.hom).mp (congrArg Subtype.val h)

/-- The base changed tangent of the chart, in the torus itself. -/
def RegularChart.geometricPoint (E : Type u) [Field E] [Algebra F E]
    {x : Space G} (X : RegularChart x) :
    lieKernel ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj X.T).toGrp E :=
  (kernelBaseChangeEquiv F E X.T.toGrp E).symm
    (lieKernelMap X.T.toGrp (Algebra.ofId F E) X.t)

variable {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]

theorem RegularChart.geometricPoint_map {x : Space G} {y : Space M}
    (X : RegularChart x) (Y : RegularChart y) (f : X.T ⟶ Y.T)
    (hf : targetMap (CommGroupScheme.groupHom f) F X.t = Y.t) :
    targetMap (CommGroupScheme.groupHom ((CBC).map f)) K (X.geometricPoint K) =
      Y.geometricPoint K := by
  have : IsAffineHom X.T.toGrp.X.hom := isAffineHom_of_isMaximalTorus X.maximal
  have : IsAffineHom Y.T.toGrp.X.hom := isAffineHom_of_isMaximalTorus Y.maximal
  have h := baseChange_targetMapLinear (K := K) (CommGroupScheme.groupHom f) (Additive.ofMul X.t)
  have he : targetMapLinear (CommGroupScheme.groupHom f) F (Additive.ofMul X.t) =
      Additive.ofMul Y.t := congrArg Additive.ofMul hf
  rw [he] at h
  exact congrArg Additive.toMul h.symm

private theorem adjoint_fix {E : Type u} [Field E]
    {N : GroupScheme (Spec (CommRingCat.of E))} [IsAffineHom N.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of E))} [IsAffineHom T.toGrp.X.hom]
    {i : T.toGrp ⟶ N} {g : Over.mk (𝟙 (Spec (CommRingCat.of E))) ⟶ N.X}
    {θ : T ≅ T} {t : lieKernel T.toGrp E}
    (hn : IsNormalizingPoint i g θ) (hfix : targetMap (CommGroupScheme.groupHom θ.hom) E t = t) :
    adjoint N E (N.constantPoint g _) (targetMapLinear i E (Additive.ofMul t)) =
      targetMapLinear i E (Additive.ofMul t) := by
  have hf : targetMapLinear (CommGroupScheme.groupHom θ.hom) E (Additive.ofMul t) =
      Additive.ofMul t := congrArg Additive.ofMul hfix
  have h := congrArg (fun f => targetMapLinear f E (Additive.ofMul t))
    (show i ≫ (N.innerIso g).hom = CommGroupScheme.groupHom θ.hom ≫ i from hn)
  simpa only [targetMapLinear_comp, LinearMap.comp_apply, hf, targetMapLinear_innerIso] using h

private theorem RegularChart.mem_of_adjoint_fix {x : Space G} (X : RegularChart x)
    (g : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ ((BC).obj G).X)
    (h : adjoint ((BC).obj G) K (((BC).obj G).constantPoint g _)
      ((kernelBaseChangeLinearEquiv F K G K).symm (lieKernelMapLinear G (Algebra.ofId F K) x)) =
        (kernelBaseChangeLinearEquiv F K G K).symm (lieKernelMapLinear G (Algebra.ofId F K) x)) :
    basePoints F K G g ∈ (affinePointsTarget X.T.toGrp X.i (CommAlgCat.of F K)).range := by
  have hg : GeometricLie.sectionOver K (basePoints F K G g) = g :=
    (basePoints F K G).injective (basePoints_sectionOver G _)
  have ha := congrArg (kernelBaseChangeLinearEquiv F K G K) h
  rw [kernelBaseChangeLinearEquiv_adjoint, ← hg,
    GeometricLie.affineBaseChangeEquiv_constantPoint_sectionOver,
    LinearEquiv.apply_symm_apply] at ha
  change basePoints F K G g ∈ (SubgroupFunctor.range X.i).carrier
    ((algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F K)))
  rw [X.represents.2, mem_elementCentralizer_adjoint_iff]
  exact ha

private theorem trivial_normalizer {E : Type u} [Field E]
    {N : GroupScheme (Spec (CommRingCat.of E))} {T : CommGroupScheme (Spec (CommRingCat.of E))}
    {i : T.toGrp ⟶ N} [Mono i.hom.hom.left]
    {g : Over.mk (𝟙 (Spec (CommRingCat.of E))) ⟶ N.X}
    {θ : T ≅ T} (hn : IsNormalizingPoint i g θ)
    (hg : g ∈ (SubgroupFunctor.range i).carrier (Over.mk (𝟙 (Spec (CommRingCat.of E))))) :
    θ = Iso.refl _ := by
  have hc := range_le_torusCentralizer i _ hg
  rw [mem_torusCentralizer_base_iff] at hc
  exact hn.unique _ (isNormalizingPoint_refl_iff.2 hc)

section
variable [LocallyOfFiniteType G.X.hom] [Smooth G.X.hom]

/-- A normalizer fixing the tangent coordinate of a regular chart belongs to the torus,
so its action on the torus is trivial. -/
theorem RegularChart.normalizer_of_fixes {x : Space G} (X : RegularChart x)
    {g : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ ((BC).obj G).X}
    {θ : (CBC).obj X.T ≅ (CBC).obj X.T}
    (hn : IsNormalizingPoint ((BC).map X.i) g θ)
    (hfix : targetMap (CommGroupScheme.groupHom θ.hom) K (X.geometricPoint K) =
      X.geometricPoint K) :
    basePoints F K G g ∈ (affinePointsTarget X.T.toGrp X.i (CommAlgCat.of F K)).range ∧
      θ = Iso.refl _ := by
  have : IsAffineHom X.T.toGrp.X.hom := isAffineHom_of_isMaximalTorus X.maximal
  have : IsAffineHom ((CBC).obj X.T).toGrp.X.hom := by
    change IsAffineHom (Limits.pullback.snd X.T.toGrp.X.hom (algebraBaseMap F K))
    infer_instance
  have he : targetMapLinear ((BC).map X.i) K (Additive.ofMul (X.geometricPoint K)) =
      (kernelBaseChangeLinearEquiv F K G K).symm (lieKernelMapLinear G (Algebra.ofId F K) x) := by
    have h := baseChange_targetMapLinear (K := K) X.i (Additive.ofMul X.t)
    have hp : targetMapLinear X.i F (Additive.ofMul X.t) = x := congrArg Additive.ofMul X.point
    rw [hp] at h
    exact h.symm
  have hmem := X.mem_of_adjoint_fix g (by
    rw [← he]
    exact adjoint_fix hn hfix)
  refine ⟨hmem, ?_⟩
  have hmem' := (mem_range_iff_basePoints X.i _).mp hmem
  rw [MulEquiv.symm_apply_apply] at hmem'
  have : IsClosedImmersion ((BC).map X.i).hom.hom.left :=
    ((maximalTorusBaseChange F K G _ _ X.maximal.1 X.maximal.2.1).mp X.maximal).2.1
  exact trivial_normalizer hn hmem'

variable [IsSepClosed K]

/-- A rational isomorphism induced by conjugation has Galois error in the source torus. -/
theorem RegularChart.galois_mem_of_conj {x y : Space G} (X : RegularChart x)
    (Y : RegularChart y) (φ : X.T ≅ Y.T) (g : affinePoints G (CommAlgCat.of F K))
    (hg : ∀ t, affinePointsTarget Y.T.toGrp Y.i (CommAlgCat.of F K)
        (affinePointsTarget X.T.toGrp (CommGroupScheme.groupHom φ.hom) (CommAlgCat.of F K) t) =
      g * affinePointsTarget X.T.toGrp X.i (CommAlgCat.of F K) t * g⁻¹)
    (σ : K ≃ₐ[F] K) : g⁻¹ * GaloisPoint.conjugate F K G σ g ∈
      (affinePointsTarget X.T.toGrp X.i (CommAlgCat.of F K)).range := by
  let b := g⁻¹ * GaloisPoint.conjugate F K G σ g
  have hn : IsNormalizingPoint ((BC).map X.i) ((basePoints F K G).symm b)
      (Iso.refl ((CBC).obj X.T)) := by
    apply isNormalizingPoint_refl_iff.mpr
    rw [baseChange_comp_innerIso X.i X.i X.maximal.1 (Iso.refl X.T) b]
    · rw [Iso.refl_hom, CategoryTheory.Functor.map_id]
      exact Category.id_comp _
    intro t
    have hσ := congrArg (GaloisPoint.conjugate F K G σ)
      (hg (GaloisPoint.conjugate F K X.T.toGrp σ⁻¹ t))
    simp only [← LocalQuotientSurjectivity.affinePointsTarget_conjugate,
      ← GaloisPoint.conjugate_mul, mul_inv_cancel, GaloisPoint.conjugate_one,
      map_mul, map_inv] at hσ
    rw [hg] at hσ
    have hid : affinePointsTarget X.T.toGrp (CommGroupScheme.groupHom (Iso.refl X.T).hom)
        (CommAlgCat.of F K) t = t := Category.comp_id t
    rw [hid]
    let u := affinePointsTarget X.T.toGrp X.i (CommAlgCat.of F K) t
    calc u = g⁻¹ * (g * u * g⁻¹) * g := by group
         _ = b * u * b⁻¹ := by
           rw [show g * u * g⁻¹ = GaloisPoint.conjugate F K G σ g * u *
             (GaloisPoint.conjugate F K G σ g)⁻¹ from hσ]
           dsimp only [b]
           group
  have hr := (X.normalizer_of_fixes hn (by
    apply Subtype.ext
    exact Category.comp_id _)).1
  rwa [MulEquiv.apply_symm_apply] at hr

end

namespace OrdinaryContext.Diagram

variable {S H : GroupScheme (Spec (CommRingCat.of F))}
  [LocallyOfFiniteType G.X.hom]
  [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
  {C : OrdinaryContext K G S H} {y : Space H} {x : Space G}
  (d e : C.Diagram y x)

/-- The element of the simply connected cover comparing two lifts. -/
abbrev liftRatio := e.lift * d.lift⁻¹

/-- A common identification of the two target tori and of their preimages in the
simply connected cover, induced by the ratio of the chosen lifts. -/
structure TorusComparison where
  φ : d.target.Z.T ≅ e.target.Z.T
  φsc : d.choice.scTorus ≅ e.choice.scTorus
  point : targetMap (CommGroupScheme.groupHom φ.hom) F d.target.Z.t = e.target.Z.t
  torus : ∀ t, torusPoints F K e.choice
      (affinePointsTarget _ (CommGroupScheme.groupHom φ.hom) (CommAlgCat.of F K) t) =
    coverPoints F K C.sc (d.liftRatio e) * torusPoints F K d.choice t *
      (coverPoints F K C.sc (d.liftRatio e))⁻¹
  sc : ∀ t, scTorusPoints F K e.choice
      (affinePointsTarget _ (CommGroupScheme.groupHom φsc.hom) (CommAlgCat.of F K) t) =
    d.liftRatio e * scTorusPoints F K d.choice t * (d.liftRatio e)⁻¹

omit [LocallyOfFiniteType G.X.hom] in
theorem TorusComparison.rootValue {d e : C.Diagram y x} (q : d.TorusComparison e)
    (α : splitCharacters F K e.target.Z.T) :
    d.rootValue ((CBC).map q.φ.hom ≫ α) = e.rootValue α := by
  have ht := d.target.Z.geometricPoint_map (K := K) e.target.Z q.φ.hom q.point
  change (characterValue ((CBC).map q.φ.hom ≫ α) (d.target.Z.geometricPoint K).val :
    DualNumber K).snd = (characterValue α (e.target.Z.geometricPoint K).val : DualNumber K).snd
  rw [← ht, characterValue_comp]
  rfl

omit [LocallyOfFiniteType G.X.hom] in
private theorem exists_inner_iso :
    ∃ φ : d.target.Z.T ≅ e.target.Z.T,
      targetMap (CommGroupScheme.groupHom φ.hom) F d.target.Z.t = e.target.Z.t ∧
      ∀ t, torusPoints F K e.choice
        (affinePointsTarget _ (CommGroupScheme.groupHom φ.hom) (CommAlgCat.of F K) t) =
      coverPoints F K C.sc (d.liftRatio e) * torusPoints F K d.choice t *
        (coverPoints F K C.sc (d.liftRatio e))⁻¹ := by
  obtain ⟨ψ, hψ, ht⟩ := d.X.exists_iso e.X
  let φ := d.b.symm ≪≫ ψ ≪≫ e.b
  have hφ : d.b.hom ≫ φ.hom = ψ.hom ≫ e.b.hom := by simp [φ]
  refine ⟨φ, ?_, ?_⟩
  · rw [← d.point, ← targetMap_comp_apply, ← groupHom_comp_groupHom, hφ,
      groupHom_comp_groupHom, targetMap_comp_apply, ht, e.point]
  intro t
  let p := affinePointsTarget _ (CommGroupScheme.groupHom d.b.inv) (CommAlgCat.of F K) t
  have hp : affinePointsTarget _ (CommGroupScheme.groupHom d.b.hom) (CommAlgCat.of F K) p = t :=
    affinePointsTarget_inv_hom d.b.symm t
  rw [← hp, ← TransferFactor.affinePointsTarget_comp (CommGroupScheme.groupHom d.b.hom),
    ← groupHom_comp_groupHom, hφ,
    groupHom_comp_groupHom, TransferFactor.affinePointsTarget_comp]
  change affinePointsTarget _ e.target.Z.i _ _ =
    _ * affinePointsTarget _ d.target.Z.i _ _ * _
  rw [e.inner, d.inner, ← TransferFactor.affinePointsTarget_comp, hψ, liftRatio, map_mul, map_inv]
  group

/-- Compare two diagrams above the same pair, using the chart of the inner form. -/
theorem nonempty_torusComparison [IsSepClosure F K] [Smooth S.X.hom] :
    Nonempty (d.TorusComparison e) := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  obtain ⟨φ, ht, hφ⟩ := exists_inner_iso d e
  have hgal := d.target.Z.galois_mem_of_conj e.target.Z φ
    (coverPoints F K C.sc (d.liftRatio e)) hφ
  obtain ⟨φsc, hsc⟩ := exists_scTorusIso_of_conj C.sc d.target.Z.i d.target.Z.maximal
    e.target.Z.i e.target.Z.maximal (d.liftRatio e) (by
      intro p
      let t := affinePointsTarget _ (CommGroupScheme.groupHom φ.inv) (CommAlgCat.of F K) p
      have hp : affinePointsTarget _ (CommGroupScheme.groupHom φ.hom) (CommAlgCat.of F K) t = p :=
        affinePointsTarget_inv_hom φ.symm p
      refine ⟨t, ?_⟩
      have h := hφ t
      rw [hp] at h
      exact h) hgal
  exact ⟨φ, φsc, ht, hφ, hsc⟩

end OrdinaryContext.Diagram

end Langlands.Endoscopy.LieTrace
