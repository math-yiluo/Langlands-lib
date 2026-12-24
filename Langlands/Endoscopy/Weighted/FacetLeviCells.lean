import Langlands.Endoscopy.Weighted.FacetCellExpansion
import Langlands.Endoscopy.Weighted.LeadingLeviOrbit
import Langlands.Endoscopy.Weighted.FacetFaceRadical
import Langlands.Endoscopy.Weighted.ParabolicCellProof

/-! # Orbital integrals over the cells of a parabolic -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard QuotientIntegration
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie ENNReal

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

namespace Inherited.Parabolic

variable {D : BasedDatum.{i,x,y}} {I R R₀ S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {t₀ : Transport R₀ k} {v₀ v : ToralPoint D ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P} {Z : Residual t v}
  {Y₀ : Inherited t₀ S W v₀ e P} {Z₀ : Residual t₀ v} {U₀ : Y₀.At Z₀}

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
private local instance pt : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
private local instance ms : MeasurableSpace (rationalPoints G) := borel _
private local instance bs : BorelSpace (rationalPoints G) := ⟨rfl⟩
private local instance tg [LocallyOfFiniteType G.X.hom] : IsTopologicalGroup (rationalPoints G) :=
  rationalPoint_isTopologicalGroup F G
private local instance qm [LocallyOfFiniteType G.X.hom] (H : Subgroup (rationalPoints G)) :
    MeasurableSpace (LeftQuotient H) := borel _
private local instance qb [LocallyOfFiniteType G.X.hom] (H : Subgroup (rationalPoints G)) :
    BorelSpace (LeftQuotient H) := ⟨rfl⟩

variable (J : Y.Parabolic T q) (z : RationalLie.Space Y.M.G)

/-- The class in the orbit quotient of `G` of `l g`, for `l` in the Levi. -/
def orbitPoint (g : rationalPoints Y.C.G) :
    LeftQuotient (J.centralizer z) →
      LeftQuotient (stabilizer (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z)) :=
  descend (J.centralizer z)
    (fun l => leftQuotientMap _ (rationalPoints.map J.l l * g)) (by
      intro h l
      apply Quotient.sound
      change QuotientGroup.rightRel _ _ _
      rw [QuotientGroup.rightRel_apply, map_mul]
      have hh := (J.mem_centralizer_iff z h.val).mp h.property
      simpa [mul_assoc] using inv_mem hh)

theorem orbitPoint_mk (g : rationalPoints Y.C.G) (l : rationalPoints J.L.G) :
    J.orbitPoint z g (Quotient.mk _ l) = leftQuotientMap _ (rationalPoints.map J.l l * g) := rfl

variable {w' : ToralPoint D ℚ} {Z' : Residual t w'}

/-- The image in the orbit quotient of `G` of the cell `Q(F) K' n`, for the compact `K'` of a
position `D'`. -/
def cellRegion (D' : Y.At Z') (n : rationalPoints Y.C.G) :
    Set (LeftQuotient (stabilizer (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z))) :=
  rightTranslate _ n '' (leftQuotientMap _ '' {g | ∃ l b,
    (rationalPoints.map J.l l * J.unipotent b)⁻¹ * g ∈ D'.compact.K})

/-- The product of the masses of `L(F) ∩ K'` and `U(F) ∩ K'` for the compact `K'` of a
position `D'`, the Levi measure normalized by its integral model. -/
def cellMass (D' : Y.At Z') (du : Measure (rationalPoints J.U)) : ℝ≥0∞ :=
  RationalLie.groupHaar J.model
      (rationalPoints.map J.l ⁻¹' (D'.compact.K : Set (rationalPoints Y.C.G))) *
    du (J.unipotent ⁻¹' (D'.compact.K : Set (rationalPoints Y.C.G)))

theorem cellMass_toReal {U : Y.At Z} (i : U.Inclusion U₀) {a : CellMotion t t₀ v}
    (r : Inherited.Representative i a) (du : Measure (rationalPoints J.U)) :
    (J.cellMass r.moved du).toReal = J.leviMass U r.n * J.radicalMass U r.n du := by
  have h1 : rationalPoints.map J.l ⁻¹' (r.moved.compact.K : Set (rationalPoints Y.C.G)) =
      {l | r.n⁻¹ * rationalPoints.map J.l l * r.n ∈ U.compact.K} :=
    Set.ext fun _ => U.mem_conjugate r.moved r.graded.carries _
  have h2 : J.unipotent ⁻¹' (r.moved.compact.K : Set (rationalPoints Y.C.G)) =
      {b | r.n⁻¹ * J.unipotent b * r.n ∈ U.compact.K} :=
    Set.ext fun _ => U.mem_conjugate r.moved r.graded.carries _
  rw [cellMass, ENNReal.toReal_mul, h1, h2]
  rfl

/-- A point of the orbit quotient of `G` lies in the region of a cell exactly when its
representatives lie in the cell. -/
theorem mem_cellRegion
    (hz : stabilizer (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z) ≤
      (rationalPoints.map Y.i).range)
    {U : Y.At Z} (i : U.Inclusion U₀) {a : CellMotion t t₀ v}
    (r : Inherited.Representative i a) (g : rationalPoints Y.C.G) :
    leftQuotientMap _ g ∈ J.cellRegion z r.moved r.n ↔ g ∈ J.cell U r.n := by
  rw [J.mem_cell i r g]
  constructor
  · rintro ⟨_, ⟨g', ⟨l, b, hk⟩, rfl⟩, he⟩
    have he' : Quotient.mk (QuotientGroup.rightRel
        (stabilizer (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z))) (g' * r.n) =
        Quotient.mk _ g := he
    have hh : g * (g' * r.n)⁻¹ ∈
        stabilizer (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z) :=
      QuotientGroup.rightRel_apply.mp (Quotient.exact he')
    obtain ⟨x, hx⟩ := hz hh
    have hx' : rationalPoints.map J.l (rationalPoints.map J.j x) = g * (g' * r.n)⁻¹ := by
      rw [← hx, ← J.inclusion]
      simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
    refine ⟨rationalPoints.map J.j x * l, b, ?_⟩
    have heq : (rationalPoints.map J.l (rationalPoints.map J.j x * l) * J.unipotent b)⁻¹ *
        (g * r.n⁻¹) = (rationalPoints.map J.l l * J.unipotent b)⁻¹ * g' := by
      rw [map_mul, hx']
      group
    rw [heq]
    exact hk
  · rintro ⟨l, b, hk⟩
    refine ⟨leftQuotientMap _ (g * r.n⁻¹), ⟨g * r.n⁻¹, ⟨l, b, hk⟩, rfl⟩, ?_⟩
    change Quotient.mk _ (g * r.n⁻¹ * r.n) = Quotient.mk _ g
    rw [inv_mul_cancel_right]

/-- One cell of the orbit quotient of `G`, parametrized by the orbit quotient of the Levi, the
radical and the compact `K'` (Waldspurger 2009, §5.3, proof of Lemme 5.1, (3)): the instance of
`parabolicCell` for a parabolic of the facet. -/
theorem measurePreserving_cell
    (hz : stabilizer (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z) ≤
      (rationalPoints.map Y.i).range)
    (m : OrbitMeasure Y.base.model (Lie.targetMapLinear Y.i F z))
    (mL : OrbitMeasure J.model (J.point z))
    (hm : mL.dt = m.dt.map (J.centralizerEquiv z hz).symm)
    (du : Measure (rationalPoints J.U)) [du.IsHaarMeasure]
    (D' : Y.At Z') (hD : J.Projects D') (n : rationalPoints Y.C.G) :
    IsOpen (J.cellRegion z D' n) ∧ 0 < J.cellMass D' du ∧ J.cellMass D' du < ⊤ ∧
      MeasurePreserving (fun p : LeftQuotient (J.centralizer z) ×
          (rationalPoints J.U × rationalPoints Y.C.G) =>
          J.orbitPoint z (J.unipotent p.2.1 * p.2.2 * n) p.1)
        ((J.cellMass D' du)⁻¹ • mL.ν.prod (du.prod ((RationalLie.groupHaar Y.base.model).restrict
          (D'.compact.K : Set (rationalPoints Y.C.G)))))
        (m.ν.restrict (J.cellRegion z D' n)) := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have := rationalPoint_t2Space F Y.C.G
  have := rationalPoint_locallyCompactSpace F Y.C.G
  have := rationalPoint_secondCountableTopology F Y.C.G
  have := rationalPoint_t2Space F J.L.G
  have := rationalPoint_locallyCompactSpace F J.L.G
  have := rationalPoint_secondCountableTopology F J.L.G
  have := rationalPoint_t2Space F J.U
  have := rationalPoint_locallyCompactSpace F J.U
  have := rationalPoint_secondCountableTopology F J.U
  have : IsClosedImmersion J.l.hom.hom.left := J.restricts.closed
  have hi := isClosedEmbedding_rationalPointMap F J.l.hom.hom
  have : IsClosedImmersion (J.u ≫ J.Q.p).hom.hom.left :=
    J.radical.isClosedSubgroup.comp J.Q.parabolic.isClosedSubgroup
  have hj := isClosedEmbedding_rationalPointMap F (J.u ≫ J.Q.p).hom.hom
  let i : rationalPoints J.L.G →ₜ* rationalPoints Y.C.G := ⟨rationalPoints.map J.l, hi.continuous⟩
  let j : rationalPoints J.U →ₜ* rationalPoints Y.C.G := ⟨J.unipotent, hj.continuous⟩
  have hcomm (a : rationalPoints J.L.G) (b : rationalPoints J.U) :
      ∃ c : rationalPoints J.U, j b * i a = i a * j c := by
    obtain ⟨c, hc⟩ := J.levi_mul_unipotent a⁻¹ b
    refine ⟨c, ?_⟩
    change J.unipotent b * rationalPoints.map J.l a = rationalPoints.map J.l a * J.unipotent c
    rw [map_inv] at hc
    calc J.unipotent b * rationalPoints.map J.l a
        = rationalPoints.map J.l a * ((rationalPoints.map J.l a)⁻¹ * J.unipotent b) *
          rationalPoints.map J.l a := by group
      _ = rationalPoints.map J.l a * (J.unipotent c * (rationalPoints.map J.l a)⁻¹) *
          rationalPoints.map J.l a := by rw [hc]
      _ = rationalPoints.map J.l a * J.unipotent c := by group
  have hA := (RationalLie.stabilizerStatement J.L.G (J.point z)).1
  have hH := (RationalLie.stabilizerStatement Y.C.G (Lie.targetMapLinear Y.i F z)).1
  have h1 : Measurable (J.centralizerEquiv z hz) :=
    (J.centralizerEquiv z hz).continuous.measurable
  have h2 : Measurable (J.centralizerEquiv z hz).symm :=
    (J.centralizerEquiv z hz).symm.continuous.measurable
  have hmap : mL.dt.map (J.centralizerEquiv z hz) = m.dt := by
    rw [hm, Measure.map_map h1 h2, show (J.centralizerEquiv z hz) ∘ (J.centralizerEquiv z hz).symm
      = id from funext (J.centralizerEquiv z hz).apply_symm_apply, Measure.map_id]
  obtain ⟨ho, hc0, hct, hmp⟩ := parabolicCell i j ⟨D'.compact.K, D'.compact.isOpen⟩ hi hj
    D'.compact.isCompact hcomm hD (J.centralizer z) _ hA hH (J.centralizerEquiv z hz)
    (fun _ => rfl) (RationalLie.groupHaar Y.base.model) (RationalLie.groupHaar J.model) du
    mL.dt m.dt hmap mL.ν m.ν mL.compatible m.compatible n
  refine ⟨ho, hc0, hct, ?_⟩
  convert hmp using 1
  · funext p
    obtain ⟨a, b, g⟩ := p
    induction a using Quotient.inductionOn with
    | h l =>
      change leftQuotientMap _ (rationalPoints.map J.l l * (J.unipotent b * g * n)) =
        leftQuotientMap _ (rationalPoints.map J.l l * (J.unipotent b * g) * n)
      simp only [mul_assoc]
  all_goals rfl

private theorem integral_comp_of_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {m₁ : Measure α} {m₂ : Measure β} {φ : α → β}
    (h : MeasurePreserving φ m₁ m₂) {f : β → ℂ} (hf : AEStronglyMeasurable f m₂) :
    ∫ x, f (φ x) ∂m₁ = ∫ y, f y ∂m₂ := by
  rw [← h.map_eq, integral_map h.measurable.aemeasurable (by rwa [h.map_eq])]

/-- The pulled back integrand of a cell is integrable for the product of the orbit measure of
the Levi, the Haar measure of the radical and the Haar measure of `G` on `K'`. -/
theorem integrable_cell
    (hz : stabilizer (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z) ≤
      (rationalPoints.map Y.i).range)
    (m : OrbitMeasure Y.base.model (Lie.targetMapLinear Y.i F z))
    (mL : OrbitMeasure J.model (J.point z))
    (hm : mL.dt = m.dt.map (J.centralizerEquiv z hz).symm)
    (du : Measure (rationalPoints J.U)) [du.IsHaarMeasure]
    (D' : Y.At Z') (hD : J.Projects D') (n : rationalPoints Y.C.G)
    {f : LeftQuotient (stabilizer (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z)) → ℂ}
    (hf : Integrable f m.ν) :
    Integrable (fun p : LeftQuotient (J.centralizer z) ×
        (rationalPoints J.U × rationalPoints Y.C.G) =>
        f (J.orbitPoint z (J.unipotent p.2.1 * p.2.2 * n) p.1))
      (mL.ν.prod (du.prod ((RationalLie.groupHaar Y.base.model).restrict
        (D'.compact.K : Set (rationalPoints Y.C.G))))) := by
  obtain ⟨-, hc0, hct, hmp⟩ := J.measurePreserving_cell z hz m mL hm du D' hD n
  have h := (hmp.integrable_comp hf.integrableOn.aestronglyMeasurable).mpr hf.integrableOn
  exact (integrable_smul_measure (ENNReal.inv_ne_zero.mpr hct.ne)
    (ENNReal.inv_ne_top.mpr hc0.ne')).mp h

/-- **Cell expansion of an orbital integral on `G`** (Waldspurger 2009, §5.3, proof of Lemme 5.1, (3)).
If the cells `Q(F) K_c n_c` of the representatives `r c` partition `G(F)`, where `K_c` is the
moved compact of `r c`, the integral of an integrable function over the orbit quotient of `G` is
the sum over the cells of the integrals over the orbit quotient of the Levi, the radical and
`K_c` of its value at `l u g n_c`, divided by `mes(L(F) ∩ n_c K n_c⁻¹) mes(U(F) ∩ n_c K n_c⁻¹)`. -/
theorem integral_eq_sum_cells
    (hz : stabilizer (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z) ≤
      (rationalPoints.map Y.i).range)
    (m : OrbitMeasure Y.base.model (Lie.targetMapLinear Y.i F z))
    (mL : OrbitMeasure J.model (J.point z))
    (hm : mL.dt = m.dt.map (J.centralizerEquiv z hz).symm)
    (du : Measure (rationalPoints J.U)) [du.IsHaarMeasure]
    {U : Y.At Z} (i : U.Inclusion U₀) {nc : ℕ} {a : Fin nc → CellMotion t t₀ v}
    {r : ∀ c, Inherited.Representative i (a c)} (hC : J.Cells i r)
    (f : LeftQuotient (stabilizer (rationalPoints Y.C.G) (Lie.targetMapLinear Y.i F z)) → ℂ)
    (hf : Integrable f m.ν) :
    ∫ x, f x ∂m.ν = ∑ c, (J.leviMass U (r c).n * J.radicalMass U (r c).n du)⁻¹ •
      ∫ p, f (J.orbitPoint z (J.unipotent p.2.1 * p.2.2 * (r c).n) p.1)
        ∂(mL.ν.prod (du.prod ((RationalLie.groupHaar Y.base.model).restrict
          ((r c).moved.compact.K : Set (rationalPoints Y.C.G))))) := by
  have hcover : (⋃ c, J.cellRegion z (r c).moved (r c).n) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨g, rfl⟩ := Quotient.mk_surjective x
    obtain ⟨c, hc, -⟩ := hC.1 g
    exact Set.mem_iUnion.mpr ⟨c, (J.mem_cellRegion z hz i (r c) g).mpr hc⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun c => J.cellRegion z (r c).moved (r c).n) := by
    intro c c' hne
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨g, rfl⟩ := Quotient.mk_surjective x
    exact hne ((hC.1 g).unique ((J.mem_cellRegion z hz i (r c) g).mp hx)
      ((J.mem_cellRegion z hz i (r c') g).mp hx'))
  have hmeas (c : Fin nc) : MeasurableSet (J.cellRegion z (r c).moved (r c).n) :=
    (J.measurePreserving_cell z hz m mL hm du (r c).moved (hC.2 c) (r c).n).1.measurableSet
  have hu : ∫ x, f x ∂m.ν = ∫ x in ⋃ c, J.cellRegion z (r c).moved (r c).n, f x ∂m.ν := by
    rw [hcover, Measure.restrict_univ]
  rw [hu, integral_iUnion_fintype hmeas hdisj fun _ => hf.integrableOn]
  refine Finset.sum_congr rfl fun c _ => ?_
  obtain ⟨-, -, -, hmp⟩ := J.measurePreserving_cell z hz m mL hm du (r c).moved (hC.2 c) (r c).n
  rw [← integral_comp_of_measurePreserving hmp hf.integrableOn.aestronglyMeasurable,
    integral_smul_measure, ENNReal.toReal_inv, J.cellMass_toReal i (r c) du]

end Inherited.Parabolic

end Langlands.Endoscopy.Weighted.Facet
