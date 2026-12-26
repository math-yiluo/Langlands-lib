import Langlands.Endoscopy.Weighted.FacetFixerRadical
import Langlands.Endoscopy.Weighted.FacetChartDirection
import Langlands.Endoscopy.Weighted.FacetApartmentSigns
import Langlands.Endoscopy.Weighted.FacetApartmentDescent
import Langlands.Endoscopy.Weighted.FacetQuotients
import Langlands.Endoscopy.Weighted.FacetLatticeTopologyProof
import Langlands.Endoscopy.Weighted.UnipotentHaarProof
import Langlands.GroupScheme.Rational.AffineWeilParabolicRadicalTransportProof
import Langlands.GroupScheme.Rational.RootKernelIdentityWeights

/-! # The radical change of variables from its version at the full fixer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie ENNReal

attribute [local instance] lieSpaceTop lieSpaceMeasurable

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

variable {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

/-- Regularity on given roots passes from a restricted chart to the ambient chart. -/
theorem Chart.Restricts.regularIn {C : Chart R P} {M : Chart S P} {h : S ⊆ R}
    {j : M.G ⟶ C.G} (hj : C.Restricts M h j) {T : Set D.I} {z : RationalLie.Space M.G}
    (hz : M.RegularIn T z) : C.RegularIn T (Lie.targetMapLinear j F z) := by
  obtain ⟨X, g, hX, hg⟩ := hz
  refine ⟨X, g ≫ j.hom.hom, hX, ?_⟩
  have e1 : (GeometricLie.extend (SeparableClosure F) C.G (Lie.targetMapLinear j F z)).val =
      Lie.targetMapLinear j (SeparableClosure F)
        (GeometricLie.extend (SeparableClosure F) M.G z).val :=
    (lieKernelHomLinear_map j (Algebra.ofId F _) z).symm
  rw [e1, ← lieKernelHomLinear_adjoint, hg, hj.expand]
  congr
  funext a
  simp [insertRoots]

namespace Inherited.Parabolic

variable {I T q : Set D.I} {t : Transport R k} {v₀ v : ToralPoint D ℚ} {d : ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {Y : Inherited t S W v₀ e P} {Z : Residual t v}

/-- For a cocharacter in the apartment whose parabolic is the chart parabolic,
the nonnegative roots are the parabolic roots. -/
theorem nonneg_iff (J : Y.Parabolic T q)
    {ψ : (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp ⟶ Y.C.G} {w : D.X →ₗ[ℤ] ℤ}
    (hψ : Y.C.InApartment ψ w) (hP : (Dynamic.parabolic ψ).IsRepresentedBy J.Q.p) (a : R) :
    0 ≤ w (D.datum.root a) ↔ a.val ∈ q := by
  classical
  have := J.affineQ
  have h1 := J.lie 0 (Pi.single a (1 : SeparableClosure F))
  have h2 := hψ.mem_range_iff_of_parabolic hP 0 (Pi.single a (1 : SeparableClosure F))
  rw [h1] at h2
  constructor
  · intro hw
    by_contra ha
    have := h2.2 (fun b hb => ?_) a ha
    · simp at this
    · exact Pi.single_eq_of_ne (by rintro rfl; exact absurd hb (not_lt.2 hw)) _
  · intro ha
    by_contra hw
    have := h2.1 (fun b hb => ?_) a (lt_of_not_ge hw)
    · simp at this
    · exact Pi.single_eq_of_ne (by rintro rfl; exact hb ha) _

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
private local instance pt : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
private local instance ms : MeasurableSpace (rationalPoints G) := borel _
private local instance tg [LocallyOfFiniteType G.X.hom] : IsTopologicalGroup (rationalPoints G) :=
  rationalPoint_isTopologicalGroup F G

omit [Finite k] in
private theorem real_pos {X : Type*} [MeasurableSpace X] {m : Measure X} {s : Set X}
    (h : 0 < m.real s) : m s ≠ 0 ∧ m s ≠ ⊤ := by
  refine ⟨fun h0 => ?_, fun ht => ?_⟩
  · rw [measureReal_def, h0, ENNReal.toReal_zero] at h
    exact lt_irrefl 0 h
  · rw [measureReal_def, ht, ENNReal.toReal_top] at h
    exact lt_irrefl 0 h

/-- A cocharacter in the apartment representing the parabolic and the Levi of
`J`, together with a grid for the position, the depth and the coordinates,
gives the normalized change of variables. -/
theorem nonempty_radicalMeasure (hF : FixerRadicalStatement.{i,x,y,r,u}) {N : ℕ}
    (hp : WaldspurgerGood N (ringChar k)) (hN : Module.finrank ℤ D.X ≤ N) (hv : t.Position v)
    (J : Y.Parabolic T q) (U : Y.At Z) {w : D.X →ₗ[ℤ] ℤ}
    (ν : (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp ⟶ Y.C.G) (hν : Y.C.InApartment ν w)
    (hpar : (Dynamic.parabolic ν).IsRepresentedBy J.Q.p)
    (hcen : (Dynamic.centralizer ν).IsRepresentedBy J.l)
    {c : ℕ} (hc : 0 < c) (hd : OnGrid c d) (hr : ∀ a : R, OnGrid c (v (D.datum.root a)))
    (hf : Y.f.Gridded c) : Nonempty (J.RadicalMeasure U w d c) := by
  have : IsAffineHom (Dynamic.Affine.unipotentScheme ν).X.hom :=
    (Dynamic.Affine.isClosedSubgroup_unipotentHom ν).isAffineHom
  have hu : (Dynamic.unipotent ν).IsRepresentedBy (J.u ≫ J.Q.p) :=
    AffineWeilParabolicRadicalTransport.isRepresentedBy_unipotent_of_isUnipotentRadical
      Y.C.redG ν hpar J.radical
  have : IsModuleTopology F (RationalLie.Space Y.C.G) := ⟨rfl⟩
  have : IsTopologicalAddGroup (RationalLie.Space Y.C.G) :=
    IsModuleTopology.isTopologicalAddGroup F _
  have : BorelSpace (RationalLie.Space Y.C.G) := ⟨rfl⟩
  have : BorelSpace (rationalPoints J.U) := ⟨rfl⟩
  have hclosed := UnipotentHaar.isClosed_submodule (Y.C.radicalLie ν)
  have hcl := hclosed.isClosedEmbedding_subtypeVal
  have hemb : MeasurableEmbedding (Subtype.val : Y.C.radicalLie ν → RationalLie.Space Y.C.G) :=
    MeasurableEmbedding.subtype_coe hclosed.measurableSet
  have htop := latticeTopology Y.f v 0
  let K₀ : TopologicalSpace.PositiveCompacts (Y.C.radicalLie ν) :=
    { carrier := {n | n.val ∈ Y.f.lattice v 0}
      isCompact' := hcl.isCompact_preimage htop.2.1
      interior_nonempty' := by
        exact ⟨0, interior_maximal subset_rfl (htop.1.preimage hcl.continuous)
          (Y.f.lattice v 0).zero_mem⟩ }
  let dN := Measure.addHaarMeasure K₀
  refine ⟨{
    grid := hc
    depth := hd
    roots := hr
    coeff := hf
    ν := ν
    apartment := hν
    dN := dN
    unit := Measure.addHaarMeasure_self
    change := ?_ }⟩
  intro z hz l du _ X
  have hzi : Lie.targetMapLinear J.l F (J.point z) = Lie.targetMapLinear Y.i F z := by
    rw [← J.inclusion, Lie.targetMapLinear_comp]
    rfl
  have hreg : Y.C.RegularIn R (Lie.targetMapLinear J.l F (J.point z)) :=
    hzi ▸ Y.levi.regularIn hz
  let S₀ := {b : rationalPoints J.U | Y.C.Fixes v (J.unipotent b)}
  have hmass : J.radicalMass U 1 du = du.real S₀ := by
    unfold radicalMass
    congr 1
    ext b
    simp only [inv_one, one_mul, mul_one, Set.mem_ofPred_eq]
    exact U.full _
  have hpos : 0 < du.real S₀ :=
    (hF hp hN hv Y.C Y.f Y.realizes Y.words ν w hν J.l hcen (J.u ≫ J.Q.p) hu du).1
  obtain ⟨hS0, hST⟩ := real_pos hpos
  let du₁ := (du S₀)⁻¹ • du
  have : du₁.IsHaarMeasure :=
    Measure.IsHaarMeasure.smul _ (ENNReal.inv_ne_zero.2 hST) (ENNReal.inv_ne_top.2 hS0)
  have h1 : du₁ S₀ = 1 := by
    simp only [du₁, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hS0 hST
  have hdu : du = du S₀ • du₁ := by
    simp only [du₁, smul_smul, ENNReal.mul_inv_cancel hS0 hST, one_smul]
  have key := (hF hp hN hv Y.C Y.f Y.realizes Y.words ν w hν J.l hcen (J.u ≫ J.Q.p) hu du₁).2
    h1 dN Measure.addHaarMeasure_self (J.point z) hreg l
  dsimp only at key
  obtain ⟨hcont, -, hφ⟩ := key
  let Mf : rationalPoints J.U → RationalLie.Space Y.C.G := fun b => (J.unipotent b)⁻¹ • X - X
  have hMm : Measurable Mf := (show Continuous Mf from hcont).measurable
  let κ := ENNReal.ofReal (lieDiscriminantFactor F (J.point z) /
    lieDiscriminantFactor F (Lie.targetMapLinear J.l F (J.point z)))
  have hφ' : ∀ φ : RationalLie.Space Y.C.G → ℝ≥0∞, Measurable φ →
      ∫⁻ b, φ (Mf b) ∂du₁ = κ * ∫⁻ n, φ n.val ∂dN := hφ
  have hmap : du₁.map Mf = κ • dN.map Subtype.val := by
    ext s hs
    have e1 : ∫⁻ a, s.indicator 1 a ∂(du₁.map Mf) = du₁.map Mf s := lintegral_indicator_one hs
    have e2 : ∫⁻ a, s.indicator 1 a ∂(dN.map Subtype.val) = dN.map Subtype.val s :=
      lintegral_indicator_one hs
    rw [lintegral_map (measurable_one.indicator hs) hMm] at e1
    rw [lintegral_map (measurable_one.indicator hs) measurable_subtype_coe] at e2
    rw [Measure.smul_apply, smul_eq_mul, ← e1, ← e2]
    exact hφ' _ (measurable_one.indicator hs)
  have hκ : κ ≠ 0 := by
    intro h0
    have h2 := hφ' 1 measurable_one
    rw [h0, zero_mul] at h2
    simp only [Pi.one_apply, lintegral_one] at h2
    have hle : du₁ S₀ ≤ du₁ Set.univ := measure_mono (Set.subset_univ _)
    rw [h1, h2] at hle
    simp at hle
  have hΔ : 0 < lieDiscriminantFactor F (J.point z) /
      lieDiscriminantFactor F (Lie.targetMapLinear J.l F (J.point z)) := by
    by_contra hn
    exact hκ (ENNReal.ofReal_eq_zero.2 (not_lt.1 hn))
  have hG : lieDiscriminantFactor F (Lie.targetMapLinear J.l F (J.point z)) ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hΔ
    exact lt_irrefl 0 hΔ
  have hκr : κ.toReal = lieDiscriminantFactor F (J.point z) /
      lieDiscriminantFactor F (Lie.targetMapLinear J.l F (J.point z)) :=
    ENNReal.toReal_ofReal hΔ.le
  have hm : (du S₀).toReal ≠ 0 := by
    rw [← measureReal_def]
    exact hpos.ne'
  refine ⟨by rw [hmass]; exact hpos, fun f hint => ?_⟩
  let g : RationalLie.Space Y.C.G → ℂ := fun y => f (X + y)
  have hfg : (fun b => f ((J.unipotent b)⁻¹ • X)) = fun b => g (Mf b) := by
    funext b
    simp only [g, Mf, add_sub_cancel]
  have hgN : Integrable g (dN.map Subtype.val) := hemb.integrable_map_iff.2 hint
  have hg1 : Integrable g (du₁.map Mf) := by
    rw [hmap]
    exact hgN.smul_measure ENNReal.ofReal_ne_top
  have hgM : Integrable (g ∘ Mf) du₁ :=
    (integrable_map_measure hg1.aestronglyMeasurable hMm.aemeasurable).1 hg1
  have hI1 : ∫ b, g (Mf b) ∂du₁ = κ.toReal • ∫ n, g n.val ∂dN := by
    rw [← integral_map hMm.aemeasurable hg1.aestronglyMeasurable, hmap, integral_smul_measure,
      hemb.integral_map]
  have hI : ∫ b, g (Mf b) ∂du = (du S₀).toReal • ∫ b, g (Mf b) ∂du₁ := by
    conv_lhs => rw [hdu]
    rw [integral_smul_measure]
  rw [hfg]
  refine ⟨by rw [hdu]; exact hgM.smul_measure hST, ?_⟩
  rw [hI, hI1, hmass, measureReal_def, ← hzi, hκr]
  have hm' : ((du S₀).toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm
  have hG' : (lieDiscriminantFactor F (Lie.targetMapLinear J.l F (J.point z)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 hG
  simp only [g, Complex.real_smul, Complex.ofReal_div]
  field_simp

end Inherited.Parabolic

omit [Finite k] in
private theorem onGrid_den (q : ℚ) : OnGrid q.den q := ⟨q.num, Rat.mul_den_eq_num q⟩

/-- The radical change of variables for both fields follows from its version
normalized at the full fixer of the position. -/
theorem radicalMeasure_of_fixerRadical (h : FixerRadicalStatement.{i,x,y,r,u})
    (h' : FixerRadicalStatement.{i,x,y,r,u'}) : RadicalMeasureStatement.{i,x,y,r,u,u',w} := by
  intro D I R S T q k _ _ F _ _ _ _ F' _ _ _ _ A B P A' B' P' V _ _ _ e W t v₀ v d N hp hN
    _ _ hv Y Y' Z U U' J J'
  obtain ⟨ψ, w, hψ, hP, hc⟩ := J.restricts.exists_direction J.Q
  obtain ⟨ψ', w', hψ', hP', hc'⟩ := J'.restricts.exists_direction J'.Q
  have hT := J.restricts.pairing_eq_zero_iff hψ hc
  have hT' := J'.restricts.pairing_eq_zero_iff hψ' hc'
  have hq := J.nonneg_iff hψ hP
  have hq' := J'.nonneg_iff hψ' hP'
  obtain ⟨ν', hν'⟩ := Y'.realizes.exists_inApartment w (hψ.weight_transport Y.realizes)
  have hpar : Dynamic.parabolic ν' = Dynamic.parabolic ψ' :=
    (hν'.parabolic_eq_iff hψ').2 fun a ha => (hq ⟨a, ha⟩).trans (hq' ⟨a, ha⟩).symm
  have hcen : Dynamic.centralizer ν' = Dynamic.centralizer ψ' :=
    hν'.centralizer_eq hψ' fun a ha => (hT ⟨a, ha⟩).trans (hT' ⟨a, ha⟩).symm
  obtain ⟨e₀, he₀, -, -, hf, hf'⟩ := Chart.Realizes.common_grid Y.realizes Y'.realizes Y.f Y'.f
  have := Fintype.ofFinite D.I
  let c := e₀ * d.den * ∏ a : D.I, (v (D.datum.root a)).den
  have hc0 : 0 < c :=
    Nat.mul_pos (Nat.mul_pos he₀ d.den_pos) (Finset.prod_pos fun a _ => (v _).den_pos)
  have hdc : OnGrid c d := (onGrid_den d).mono ((dvd_mul_left _ _).mul_right _)
  have hrc (a : R) : OnGrid c (v (D.datum.root a)) :=
    (onGrid_den _).mono (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ a.val)) _)
  have hec : e₀ ∣ c := (dvd_mul_right _ _).mul_right _
  exact ⟨w, c, hT, hq,
    J.nonempty_radicalMeasure h hp hN hv U ψ hψ hP ⟨J.restricts.closed.mono_overHom, hc.symm⟩
      hc0 hdc hrc (hf.mono hec),
    J'.nonempty_radicalMeasure h' hp hN hv U' ν' hν' ⟨hP'.1, hP'.2.trans hpar.symm⟩
      ⟨J'.restricts.closed.mono_overHom, (hcen.trans hc').symm⟩ hc0 hdc hrc (hf'.mono hec)⟩

end Langlands.Endoscopy.Weighted.Facet
