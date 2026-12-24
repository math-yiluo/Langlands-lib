import Langlands.Endoscopy.Weighted.FacetFaceTop
import Langlands.Endoscopy.Weighted.FacetLeviCells
import Langlands.Endoscopy.Weighted.FacetTranslatedMean
import Langlands.Endoscopy.Weighted.FacetRadicalTest
import Langlands.Endoscopy.Weighted.FacetFaceRadical
import Langlands.Endoscopy.Weighted.FacetLeviMass
import Langlands.Endoscopy.Weighted.FacetProjection

/-! # The inner face terms on one cell of the Levi

The inner term of a face of a facet parabolic, computed on one cell of a parabolic of the Levi
(Waldspurger 2009, §5.3, proof of Lemme 5.1, (4)–(9)). See `FacetLowerCell.md`. -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard
open ActionOrbital
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

attribute [local instance] lieSpaceTop

section Swap

variable {G A X : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  {K : Subgroup G} [MeasurableSpace X]

/-- Exchange of an integral over an open compact subgroup with an integral over another space,
when the integrand depends on the point of the compact only through a locally constant label. -/
theorem integral_swap_labels (dg : Measure G) [dg.IsHaarMeasure] (ho : IsOpen (K : Set G))
    (hc : IsCompact (K : Set G)) (π : K → A) (hπ : IsLocallyConstant π) (ν : Measure X)
    (Ψ : A → X → ℂ) (hΨ : ∀ x : K, Integrable (Ψ (π x)) ν) (f : G → X → ℂ)
    (hf : ∀ x : K, f x.val = Ψ (π x)) :
    Integrable (fun p => ∫ x in (K : Set G), f x p ∂dg) ν ∧
      ∫ x in (K : Set G), (∫ p, f x p ∂ν) ∂dg = ∫ p, (∫ x in (K : Set G), f x p ∂dg) ∂ν := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.mp hc
  have hc0 : dg.real (K : Set G) ≠ 0 := by
    have h1 : 0 < dg (K : Set G) := ho.measure_pos dg ⟨1, K.one_mem⟩
    exact (ENNReal.toReal_pos h1.ne' hc.measure_lt_top.ne).ne'
  have hz : ∀ a ∉ hπ.range_finite.toFinset,
      dg.real (Subtype.val '' {x | π x = a}) / dg.real (K : Set G) = 0 := by
    intro a ha
    have he : Subtype.val '' {x | π x = a} = (∅ : Set G) := by
      apply Set.eq_empty_of_forall_notMem
      rintro _ ⟨x, hx, _⟩
      exact ha (hπ.range_finite.mem_toFinset.mpr ⟨x, hx⟩)
    simp [he]
  have hfs : ∀ g : A → ℂ,
      ∑ᶠ a, (dg.real (Subtype.val '' {x | π x = a}) / dg.real (K : Set G)) • g a =
        ∑ a ∈ hπ.range_finite.toFinset,
          (dg.real (Subtype.val '' {x | π x = a}) / dg.real (K : Set G)) • g a := by
    intro g
    apply finsum_eq_sum_of_support_subset
    intro a ha
    by_contra hn
    exact ha (by simp only [hz a hn, zero_smul])
  have h1 : ∀ p, ∫ x in (K : Set G), f x p ∂dg = dg.real (K : Set G) •
      ∑ a ∈ hπ.range_finite.toFinset,
        (dg.real (Subtype.val '' {x | π x = a}) / dg.real (K : Set G)) • Ψ a p := by
    intro p
    have h := integral_labels dg ho hc π hπ _ (fun a => rfl) (fun a => Ψ a p) (fun x => f x p)
      (fun x => congrFun (hf x) p)
    rw [hfs] at h
    rw [← h, smul_inv_smul₀ hc0]
  have h2 : ∫ x in (K : Set G), (∫ p, f x p ∂ν) ∂dg = dg.real (K : Set G) •
      ∑ a ∈ hπ.range_finite.toFinset,
        (dg.real (Subtype.val '' {x | π x = a}) / dg.real (K : Set G)) • ∫ p, Ψ a p ∂ν := by
    have h := integral_labels dg ho hc π hπ _ (fun a => rfl) (fun a => ∫ p, Ψ a p ∂ν)
      (fun x => ∫ p, f x p ∂ν) (fun x => by rw [hf x])
    rw [hfs] at h
    rw [← h, smul_inv_smul₀ hc0]
  have hi : ∀ a ∈ hπ.range_finite.toFinset, Integrable (Ψ a) ν := by
    intro a ha
    obtain ⟨x, rfl⟩ := hπ.range_finite.mem_toFinset.mp ha
    exact hΨ x
  have hI : ∀ a ∈ hπ.range_finite.toFinset, Integrable (fun p =>
      (dg.real (Subtype.val '' {x | π x = a}) / dg.real (K : Set G)) • Ψ a p) ν :=
    fun a ha => (hi a ha).smul
      (dg.real (Subtype.val '' {x | π x = a}) / dg.real (K : Set G))
  refine ⟨?_, ?_⟩
  · simp_rw [h1]
    have := (integrable_finsetSum _ hI).smul (dg.real (K : Set G))
    refine this.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [Pi.smul_apply]
  · simp_rw [h1, h2]
    rw [integral_smul, integral_finsetSum _ hI]
    simp_rw [integral_smul]

end Swap

section Fubini

variable {X₁ X₂ X₃ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace X₃]

/-- Fubini's theorem on a triple product `m₁ × (m₂ × m₃)`, integrating the middle variable
first: if `c` times the integral over `m₂` of `f (x, y, g)` is `G g x` for `m₃`-almost every `g`,
then `c` times the integral of `f` is the iterated integral of `G`. -/
theorem integral_prod_middle (m₁ : Measure X₁) (m₂ : Measure X₂) (m₃ : Measure X₃)
    [SFinite m₁] [SFinite m₂] [SFinite m₃] (f : X₁ × X₂ × X₃ → ℂ)
    (hf : Integrable f (m₁.prod (m₂.prod m₃))) (c : ℂ) (G : X₃ → X₁ → ℂ)
    (hG : ∀ x, ∀ᵐ g ∂m₃, c * ∫ y, f (x, y, g) ∂m₂ = G g x) :
    c * ∫ p, f p ∂(m₁.prod (m₂.prod m₃)) = ∫ x, ∫ g, G g x ∂m₃ ∂m₁ := by
  rw [integral_prod _ hf, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hf.prod_right_ae] with x hx
  rw [integral_prod_symm _ hx, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hG x] with g hg
  exact hg

end Fubini

namespace Inherited

variable {D : BasedDatum.{i,x,y}} {I R R₀ S : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {t₀ : Transport R₀ k} {v₀ v : ToralPoint D ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P} {Z : Residual t v}
  {Y₀ : Inherited t₀ S W v₀ e P} {Z₀ : Residual t₀ v} {U₀ : Y₀.At Z₀}
  {U : Y.At Z} {i : U.Inclusion U₀} {a : CellMotion t t₀ v}

/-- The point `n⁻¹ g n` of the compact `K`, for a point `g` of the moved compact `n K n⁻¹`. -/
def Representative.base (r : Representative i a) (g : r.moved.compact.K) : U.compact.K :=
  ⟨r.n⁻¹ * g.val * r.n, (U.mem_conjugate r.moved r.graded.carries g.val).mp g.property⟩

theorem Representative.base_mul (r : Representative i a) (g : r.moved.compact.K) :
    g.val * r.n = r.n * (r.base g).val := by
  simp [Representative.base, mul_assoc]

end Inherited

namespace Inherited.Parabolic

variable {D : BasedDatum.{i,x,y}} {I R R₀ S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {t₀ : Transport R₀ k} {s : Transport T k}
  {v₀ v : ToralPoint D ℚ} {d : ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P} {Z : Residual t v}
  {Y₀ : Inherited t₀ S W v₀ e P} {Z₀ : Residual t₀ v} {U₀ : Y₀.At Z₀}

private local instance pt {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] :
    TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
private local instance ms {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] :
    MeasurableSpace (rationalPoints G) := borel _
private local instance bs {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] :
    BorelSpace (rationalPoints G) := ⟨rfl⟩
private local instance tg {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] : IsTopologicalGroup (rationalPoints G) :=
  rationalPoint_isTopologicalGroup F G
private local instance qm {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (H : Subgroup (rationalPoints G)) :
    MeasurableSpace (LeftQuotient H) := borel _
private local instance qb {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (H : Subgroup (rationalPoints G)) :
    BorelSpace (LeftQuotient H) := ⟨rfl⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem map_comp_point {G H K : GroupScheme (Spec (CommRingCat.of F))}
    (f : G ⟶ H) (g : H ⟶ K) (x : rationalPoints G) :
    rationalPoints.map (f ≫ g) x = rationalPoints.map g (rationalPoints.map f x) := by
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

/-- Right multiplication of the translation by the base compact does not change the weight. -/
theorem weight_eq_of_mem (J : Y.Parabolic T q) (z : RationalLie.Space Y.M.G)
    (hz : J.centralizer z ≤ (rationalPoints.map J.j).range) {x y : rationalPoints Y.C.G}
    (h : x⁻¹ * y ∈ Y.base.model.integralPoints) : J.weight z hz y = J.weight z hz x := by
  funext p
  induction p using Quotient.inductionOn with
  | h l =>
    rw [weight_mk, weight_mk]
    have hy : rationalPoints.map J.l l * y = rationalPoints.map J.l l * x * (x⁻¹ * y) := by
      group
    rw [hy, faceWeight_integral _ _ h]

/-- The weight is invariant under right translation by an open subgroup of the Levi, so it is
locally constant on the Levi quotient. -/
theorem locallyConstant_weight (J : Y.Parabolic T q) (z : RationalLie.Space Y.M.G)
    (hz : J.centralizer z ≤ (rationalPoints.map J.j).range) (x : rationalPoints Y.C.G) :
    IsLocallyConstant (J.weight z hz x) := by
  let K₀ := Y.base.model.integralPoints
  let K : Subgroup (rationalPoints J.L.G) :=
    (K₀.comap (MulAut.conj x⁻¹).toMonoidHom).comap (rationalPoints.map J.l)
  have hK : IsOpen (K : Set (rationalPoints J.L.G)) := by
    have h₀ : IsOpen (K₀ : Set (rationalPoints Y.C.G)) :=
      Y.base.model.isOpen_integralPoints_localField
    have hl : Continuous (rationalPoints.map J.l) := continuous_rationalPointMap F J.l.hom.hom
    have hconj : Continuous ((MulAut.conj x⁻¹).toMonoidHom) := by
      have he : ⇑((MulAut.conj x⁻¹).toMonoidHom) = fun g => x⁻¹ * g * x⁻¹⁻¹ := by
        funext g
        simp
      rw [he]
      exact (continuous_const.mul continuous_id).mul continuous_const
    rw [Subgroup.coe_comap, Subgroup.coe_comap]
    exact (h₀.preimage hconj).preimage hl
  apply locallyConstant_of_open_right _ hK
  intro g c hc
  rw [Subgroup.mem_comap, Subgroup.mem_comap] at hc
  have hc₃ : x⁻¹ * rationalPoints.map J.l c * x ∈ K₀ := by simpa using hc
  rw [weight_mk, weight_mk, map_mul]
  have h₁ : rationalPoints.map J.l g * rationalPoints.map J.l c * x =
      rationalPoints.map J.l g * x * (x⁻¹ * rationalPoints.map J.l c * x) := by group
  rw [h₁, faceWeight_integral _ _ hc₃]

omit [FiniteDimensional ℝ V] in
private theorem closed_orbit (J : Y.Parabolic T q) {z : RationalLie.Space Y.M.G}
    (hr : Y.M.RegularIn R z) : IsClosed (orbit (rationalPoints J.L.G) (J.point z)) := by
  obtain ⟨X, g, -, hg⟩ := hr
  have h : (Y.M.rechart g⁻¹).IsToralVector z := by
    refine ⟨X, ?_⟩
    rw [Chart.rechart_expand, ← hg]
    change _ = (adjoint Y.M.G _ g⁻¹ * adjoint Y.M.G _ g) _
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  exact RationalLie.closed_orbit_semisimple_local _ (h.semisimple.map J.j)

private theorem cell_algebra (D I : ℂ) (V L M : ℝ) (hV : V ≠ 0) :
    D * ((L * M)⁻¹ • I) = ((V / L : ℝ) : ℂ) * (V⁻¹ • (D / (M : ℂ) * I)) := by
  rw [Complex.real_smul, Complex.real_smul]
  have hv : (V : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hV
  push_cast
  linear_combination (-(D * (L : ℂ)⁻¹ * (M : ℂ)⁻¹ * I)) * mul_inv_cancel₀ hv

namespace Slice

variable {J : Y.Parabolic T q} (L : J.Slice s v d)
  (z : RationalLie.Space Y.M.G) (hz : J.centralizer z ≤ (rationalPoints.map J.j).range)
  {b : ℕ} {a : Fin b → InnerFace S T q} (Q' : ∀ j, Y.Parabolic (a j).levi (a j).roots)

/-- The average over the compact of `U` of the integrand of the inner term of the face `j`, as a
function on the orbit quotient of the Levi. -/
def innerMean (U : Y.At Z) (i : U.Inclusion U₀)
    (ψ : t.flat e T → Equiv.Perm (t₀.grade v d) → s.grade v d → ℂ) (j : Fin b)
    (p : LeftQuotient (J.centralizer z)) : ℂ := by
  classical
  exact U.volume⁻¹ • ∫ x in (U.compact.K : Set (rationalPoints Y.C.G)),
    (if hx : x ∈ U.compact.K then J.innerWeight Q' z hz j x p *
      orbitFunction (rationalPoints J.L.G) (J.point z)
        (L.b.inflate L.range_eq (ψ (J.heightVector x) (i.action d ⟨x, hx⟩))) p else 0)
    ∂(RationalLie.groupHaar Y.base.model)

/-- On a closed orbit, the inner term of a face is the orbital integral of its average
`innerMean`, which is integrable. -/
theorem innerTerm_eq_integral (m : OrbitMeasure J.model (J.point z))
    (hc : IsClosed (orbit (rationalPoints J.L.G) (J.point z)))
    (U : Y.At Z) (i : U.Inclusion U₀)
    (ψ : t.flat e T → Equiv.Perm (t₀.grade v d) → s.grade v d → ℂ) (j : Fin b) :
    Integrable (L.innerMean z hz Q' U i ψ j) m.ν ∧
      L.innerTerm z hz m Q' U i ψ j = (lieDiscriminantFactor F (J.point z) : ℂ) *
        ∫ p, L.innerMean z hz Q' U i ψ j p ∂m.ν := by
  classical
  let F₀ : rationalPoints Y.C.G → LeftQuotient (J.centralizer z) → ℂ := fun x p =>
    if hx : x ∈ U.compact.K then J.innerWeight Q' z hz j x p *
      orbitFunction (rationalPoints J.L.G) (J.point z)
        (L.b.inflate L.range_eq (ψ (J.heightVector x) (i.action d ⟨x, hx⟩))) p else 0
  let π : U.compact.K → (LeftQuotient (J.centralizer z) → ℂ) ×
      (t.flat e T × Equiv.Perm (t₀.grade v d)) :=
    fun x => (J.innerWeight Q' z hz j x.val, J.label U i d x)
  let Ψ : (LeftQuotient (J.centralizer z) → ℂ) × (t.flat e T × Equiv.Perm (t₀.grade v d)) →
      LeftQuotient (J.centralizer z) → ℂ := fun a p => a.1 p *
    orbitFunction (rationalPoints J.L.G) (J.point z) (L.b.inflate L.range_eq (ψ a.2.1 a.2.2)) p
  have hπ : IsLocallyConstant π := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
    have hn : ∀ᶠ y in nhds x, x.val⁻¹ * y.val ∈ Y.base.model.integralPoints := by
      have ho : IsOpen (Y.base.model.integralPoints : Set (rationalPoints Y.C.G)) :=
        Y.base.model.isOpen_integralPoints_localField
      have hcont : Continuous (fun y : U.compact.K => x.val⁻¹ * y.val) :=
        continuous_const.mul continuous_subtype_val
      exact hcont.continuousAt.preimage_mem_nhds (ho.mem_nhds (by simp))
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
      (J.locallyConstant_label U i d) x, hn] with y hy hk
    exact Prod.ext (J.innerWeight_eq_of_mem Q' z hz j hk) hy
  have hF : ∀ x : U.compact.K, F₀ x.val = Ψ (π x) := by
    intro x
    funext p
    simp only [F₀, dite_eq_left x.property]
    rfl
  have hΨ : ∀ x : U.compact.K, Integrable (Ψ (π x)) m.ν := fun x =>
    L.integrable_test z m hc _ (J.locallyConstant_innerWeight Q' z hz j x.val) _
  obtain ⟨hi, he⟩ := integral_swap_labels (RationalLie.groupHaar Y.base.model)
    U.compact.isOpen U.compact.isCompact π hπ m.ν Ψ hΨ F₀ hF
  refine ⟨hi.smul (U.volume⁻¹), ?_⟩
  have h1 : ∀ x ∈ (U.compact.K : Set (rationalPoints Y.C.G)),
      (if hx : x ∈ U.compact.K then
        L.innerShifted z hz m Q' j x (ψ (J.heightVector x) (i.action d ⟨x, hx⟩)) else 0) =
      (lieDiscriminantFactor F (J.point z) : ℂ) * ∫ p, F₀ x p ∂m.ν := by
    intro x hx
    have hx' : x ∈ U.compact.K := hx
    simp only [F₀, dite_eq_left hx']
    rfl
  unfold innerTerm
  rw [setIntegral_congr_fun U.compact.isOpen.measurableSet h1, integral_const_mul, he]
  unfold innerMean
  rw [integral_smul]
  exact (mul_smul_comm _ _ _).symm

/-- **The inner mean on a cell** (Waldspurger 2009, §5.3, proof of Lemme 5.1, (4)–(6)). Let `J₂`
be a parabolic of the Levi with the Levi roots of the face `j`, whose face weight is that of `Q' j`
on the Levi and whose rational points shift the height of `Q' j` uniformly, and let `r` be a
representative of a double coset for an inclusion `j₁` of a compact `U₁` of the Levi into `U`. At
the class of `m u g n` (`m` in the Levi of `J₂`, `u` in its radical, `g` in the moved compact,
`n = r.n`) the inner mean is the weight of `J₂` at `g` times the test of `J₂` at `u` of the
translated kernel test at the base point `n⁻¹ g n` of `U₁`, moved to the target of the cell. -/
theorem innerMean_cell (U : Y.At Z) (i : U.Inclusion U₀)
    (ψ : t.flat e T → Equiv.Perm (t₀.grade v d) → s.grade v d → ℂ) (j : Fin b)
    {q₂ : Set D.I} (J₂ : L.inherited.Parabolic (a j).levi q₂)
    (hz₂ : J₂.centralizer z ≤ (rationalPoints.map J₂.j).range)
    (hw : ∀ g, (Q' j).faceWeight (rationalPoints.map J.l g) = J₂.faceWeight g)
    (hq : ∀ p ∈ (rationalPoints.map J₂.Q.p).range, ∀ g g' : rationalPoints Y.C.G,
      (Q' j).heightVector (rationalPoints.map J.l p * g) -
          (Q' j).heightVector (rationalPoints.map J.l p * g') =
        (Q' j).heightVector g - (Q' j).heightVector g')
    (hp : ∀ x, J.heightVector x = t.heightProjection e (a j).levi T ((Q' j).heightVector x))
    {Z₁ : Residual s v} {U₁ : L.inherited.At Z₁} (j₁ : U₁.Inclusion U)
    (hj : ∀ x, rationalPoints.map j₁.j x = rationalPoints.map J.l x)
    (hc : Y₀.f.Restricts L.inherited.f (j₁.trans i).sub (j₁.trans i).j)
    {a' : CellMotion s t₀ v} (r : Inherited.Representative (j₁.trans i) a')
    (ub : rationalPoints J₂.U) (g : r.moved.compact.K) (m : rationalPoints J₂.L.G) :
    L.innerMean z hz Q' U i ψ j
        (J₂.orbitPoint z (J₂.unipotent ub * g.val * r.n) (Quotient.mk _ m)) =
      (J₂.weight z hz₂ g.val (Quotient.mk _ m) : ℂ) *
        J₂.test z (L.inherited.f.inflate (r.moved.compact.range_eq d)
          ((Q' j).translatedKernelTest U i (t.heightProjection e (a j).levi T) ((a j).kernel t e)
            ψ (rationalPoints.map J.l r.n) (j₁.trans i).transport
            ((Q' j).heightVector (rationalPoints.map J.l r.n * (j₁.map (r.base g)).val))
            ((j₁.trans i).action d (r.base g)) ∘ (a'.move d).symm))
          (J₂.unipotent ub) (Quotient.mk _ m) := by
  classical
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, y₀ = r.base g := ⟨_, rfl⟩
  have hgy : g.val * r.n = r.n * y₀.val := hy₀ ▸ r.base_mul g
  rw [← hy₀]
  obtain ⟨n₁, hn₁⟩ : ∃ n₁ : rationalPoints L.inherited.C.G,
      n₁ = rationalPoints.map J₂.l m * J₂.unipotent ub := ⟨_, rfl⟩
  have hn₁r : n₁ ∈ (rationalPoints.map J₂.Q.p).range := by
    rw [hn₁]
    refine Subgroup.mul_mem _ ⟨rationalPoints.map J₂.Q.l m, ?_⟩
      ⟨rationalPoints.map J₂.u ub, (map_comp_point _ _ _).symm⟩
    rw [← map_comp_point, J₂.Q.inclusion]
  have hl : rationalPoints.map J₂.l m * (J₂.unipotent ub * g.val * r.n) =
      n₁ * r.n * y₀.val := by
    rw [mul_assoc (J₂.unipotent ub), hgy, hn₁]
    simp only [mul_assoc]
  let κ := (Q' j).translatedKernelTest U i (t.heightProjection e (a j).levi T) ((a j).kernel t e)
    ψ (rationalPoints.map J.l r.n) (j₁.trans i).transport
    ((Q' j).heightVector (rationalPoints.map J.l r.n * (j₁.map y₀).val))
    ((j₁.trans i).action d y₀)
  let X : RationalLie.Space L.inherited.C.G :=
    r.n⁻¹ • (n₁⁻¹ • Lie.targetMapLinear L.inherited.i F z)
  let f : rationalPoints Y.C.G → ℂ := fun x =>
    if hx : x ∈ U.compact.K then
      L.inherited.f.inflate (U₁.compact.range_eq d) (ψ (J.heightVector x) (i.action d ⟨x, hx⟩))
          (y₀.val⁻¹ • X) *
        (a j).kernel t e
          ((Q' j).heightVector (rationalPoints.map J.l r.n * ((j₁.map y₀).val * x)) -
            (Q' j).heightVector (rationalPoints.map J.l r.n * (j₁.map y₀).val))
    else 0
  have hy : ∃ l, rationalPoints.map J.l l = (j₁.map y₀).val ∧ valuationHeight J.L.G l = 0 :=
    ⟨y₀.val, (hj y₀.val).symm, ((Chart.fixes_iff _ _ _).mp ((U₁.full _).mp y₀.property)).1⟩
  have hrn : valuationHeight J.L.G r.n = 0 :=
    ((Chart.fixes_iff _ _ _).mp ((L.points r.n).mp r.integral)).1
  have hp' : ∀ x, J.heightVector x = t.heightProjection e (a j).levi T
      ((Q' j).heightVector (rationalPoints.map J.l r.n * x)) := fun x => by
    rw [← hp, J.heightVector_mul_zero r.n hrn]
  have key := J.integral_translatedKernelTest (Q' j) U i (t.heightProjection e (a j).levi T)
    ((a j).kernel t e) ψ (rationalPoints.map J.l r.n) j₁ hc hp' y₀ hy X f
    (fun x => by simp only [f]; exact dite_eq_left x.property)
  have hk : ∀ x, (Q' j).heightVector (rationalPoints.map J.l (n₁ * r.n * y₀.val) * x) -
      (Q' j).heightVector (rationalPoints.map J.l (n₁ * r.n * y₀.val)) =
      (Q' j).heightVector (rationalPoints.map J.l r.n * ((j₁.map y₀).val * x)) -
        (Q' j).heightVector (rationalPoints.map J.l r.n * (j₁.map y₀).val) := by
    intro x
    have h1 : (j₁.map y₀).val = rationalPoints.map J.l y₀.val := hj y₀.val
    rw [h1, map_mul, map_mul]
    simp only [mul_assoc]
    exact hq n₁ hn₁r _ _
  have hpt : (n₁ * r.n * y₀.val)⁻¹ • Lie.targetMapLinear L.inherited.i F z = y₀.val⁻¹ • X := by
    simp only [X, mul_inv_rev, mul_smul]
  have hm : L.innerMean z hz Q' U i ψ j
      (J₂.orbitPoint z (J₂.unipotent ub * g.val * r.n) (Quotient.mk _ m)) =
      ((Q' j).faceWeight (rationalPoints.map J.l (n₁ * r.n * y₀.val)) : ℂ) *
        (U.volume⁻¹ • ∫ x in (U.compact.K : Set (rationalPoints Y.C.G)), f x
          ∂(RationalLie.groupHaar Y.base.model)) := by
    rw [J₂.orbitPoint_mk, hl]
    unfold innerMean
    rw [mul_smul_comm, ← integral_const_mul]
    congr 1
    refine setIntegral_congr_fun U.compact.isOpen.measurableSet fun x hx => ?_
    have hx' : x ∈ U.compact.K := hx
    simp only [f, dite_eq_left hx']
    change ((Q' j).faceWeight (rationalPoints.map J.l (n₁ * r.n * y₀.val)) : ℂ) *
        (a j).kernel t e ((Q' j).heightVector (rationalPoints.map J.l (n₁ * r.n * y₀.val) * x) -
          (Q' j).heightVector (rationalPoints.map J.l (n₁ * r.n * y₀.val))) *
        L.b.inflate L.range_eq (ψ (J.heightVector x) (i.action d ⟨x, hx'⟩))
          ((n₁ * r.n * y₀.val)⁻¹ • Lie.targetMapLinear L.inherited.i F z) = _
    rw [hk, hpt]
    exact (mul_assoc _ _ _).trans (congrArg _ (mul_comm _ _))
  have hwt : (Q' j).faceWeight (rationalPoints.map J.l (n₁ * r.n * y₀.val)) =
      J₂.weight z hz₂ g.val (Quotient.mk _ m) := by
    obtain ⟨c', hc'⟩ := J₂.levi_mul_unipotent m ub
    rw [hw, J₂.weight_mk, mul_assoc, ← hgy, hn₁, hc', mul_assoc, J₂.faceWeight_unipotent_mul,
      ← mul_assoc, J₂.faceWeight_integral _ r.integral]
  rw [hm, key, hwt]
  congr 1
  change _ = L.inherited.f.inflate (r.moved.compact.range_eq d) (κ ∘ (a'.move d).symm)
    ((J₂.unipotent ub)⁻¹ • Lie.targetMapLinear J₂.l F (m⁻¹ • J₂.point z))
  rw [(U₁.moves_of_graded r.moved r.integral r.graded d κ).test]
  congr 1
  rw [GeometricLie.target_smul, J₂.map_point z, map_inv]
  simp only [X, hn₁, mul_inv_rev, mul_smul]

/-- **The radical integral of the inner mean on a cell** (Waldspurger 2009, §5.3, proof of
Lemme 5.1, (6)–(8)). At a point `g` of the moved compact of the cell of `r`, the discriminant
factor of the Levi divided by the radical mass times the integral over the radical of `J₂` of the
inner mean at the class of `m u g n` is the discriminant factor of the Levi of `J₂` times the
weight of `J₂` at `g` times the orbit function of the radical test of the translated kernel test at
the base point `n⁻¹ g n`. -/
theorem radical_cell (hr : RadicalIntegralStatement.{i,x,y,r,u}) (U : Y.At Z)
    (i : U.Inclusion U₀) (ψ : t.flat e T → Equiv.Perm (t₀.grade v d) → s.grade v d → ℂ)
    (j : Fin b) (hreg : Y.M.RegularIn T z)
    {q₂ : Set D.I} (J₂ : L.inherited.Parabolic (a j).levi q₂)
    (hz₂ : J₂.centralizer z ≤ (rationalPoints.map J₂.j).range)
    (du : Measure (rationalPoints J₂.U)) [du.IsHaarMeasure]
    (hw : ∀ g, (Q' j).faceWeight (rationalPoints.map J.l g) = J₂.faceWeight g)
    (hq : ∀ p ∈ (rationalPoints.map J₂.Q.p).range, ∀ g g' : rationalPoints Y.C.G,
      (Q' j).heightVector (rationalPoints.map J.l p * g) -
          (Q' j).heightVector (rationalPoints.map J.l p * g') =
        (Q' j).heightVector g - (Q' j).heightVector g')
    (hp : ∀ x, J.heightVector x = t.heightProjection e (a j).levi T ((Q' j).heightVector x))
    {Z₁ : Residual s v} {U₁ : L.inherited.At Z₁} (j₁ : U₁.Inclusion U)
    (hj : ∀ x, rationalPoints.map j₁.j x = rationalPoints.map J.l x)
    (hc : Y₀.f.Restricts L.inherited.f (j₁.trans i).sub (j₁.trans i).j)
    {a' : CellMotion s t₀ v} (r : Inherited.Representative (j₁.trans i) a')
    {s₂ : Transport (a j).levi k} (L₂ : J₂.Slice s₂ a'.target d)
    [∀ q, Finite (s.grade a'.target q)] [Finite (s₂.grade a'.target d)]
    {w : D.X →ₗ[ℤ] ℤ} {c : ℕ} (M : J₂.RadicalMeasure r.moved w d c)
    (hw₀ : ∀ x : (a j).levi, w (D.datum.root x) = 0)
    (g : r.moved.compact.K) (x : LeftQuotient (J₂.centralizer z)) :
    (lieDiscriminantFactor F (J.point z) : ℂ) / J₂.radicalMass r.moved 1 du *
        ∫ ub, L.innerMean z hz Q' U i ψ j (J₂.orbitPoint z (J₂.unipotent ub * g.val * r.n) x) ∂du =
      (lieDiscriminantFactor F (J₂.point z) : ℂ) * ((J₂.weight z hz₂ g.val x : ℂ) *
        orbitFunction (rationalPoints J₂.L.G) (J₂.point z)
          (L₂.b.inflate L₂.range_eq (s.radicalTest s₂ J₂.sub w a'.target d c
            ((Q' j).translatedKernelTest U i (t.heightProjection e (a j).levi T)
              ((a j).kernel t e) ψ (rationalPoints.map J.l r.n) (j₁.trans i).transport
              ((Q' j).heightVector (rationalPoints.map J.l r.n * (j₁.map (r.base g)).val))
              ((j₁.trans i).action d (r.base g)) ∘ (a'.move d).symm))) x) := by
  induction x using Quotient.inductionOn with
  | h m =>
    obtain ⟨-, ht⟩ := M.integral_test hr hw₀ L₂ z hreg du
      ((Q' j).translatedKernelTest U i (t.heightProjection e (a j).levi T)
        ((a j).kernel t e) ψ (rationalPoints.map J.l r.n) (j₁.trans i).transport
        ((Q' j).heightVector (rationalPoints.map J.l r.n * (j₁.map (r.base g)).val))
        ((j₁.trans i).action d (r.base g)) ∘ (a'.move d).symm) (Quotient.mk _ m)
    rw [integral_congr_ae (ae_of_all du
        (fun ub => L.innerMean_cell z hz Q' U i ψ j J₂ hz₂ hw hq hp j₁ hj hc r ub g m)),
      integral_const_mul, mul_left_comm, mul_left_comm _ (J₂.weight z hz₂ g.val _ : ℂ)]
    congr 1

set_option maxHeartbeats 4000000 in
/-- **The contribution of one cell to an inner face term** (Waldspurger 2009, §5.3, proof of
Lemme 5.1, (4)–(9)). For the cell `Q₂(F) K' n` of a representative `r` (with `K'` its moved
compact), the discriminant factor of the Levi times the normalized integral of the inner mean over
the cell is `mes(K') / mes(L₂(F) ∩ n K n⁻¹)` times the slice integral of `L₂` on `K'` at the test
`ψ₂`, provided `ψ₂` is, at the height of `J₂` and the outer action of a point `g` of `K'`, the
radical test of the translated kernel test at `n⁻¹ g n`. -/
theorem innerTerm_cell (hr : RadicalIntegralStatement.{i,x,y,r,u})
    (hcl : IsClosed (orbit (rationalPoints J.L.G) (J.point z)))
    (m₀ : OrbitMeasure J.model (J.point z)) (U : Y.At Z) (i : U.Inclusion U₀)
    (ψ : t.flat e T → Equiv.Perm (t₀.grade v d) → s.grade v d → ℂ) (j : Fin b)
    (hreg : Y.M.RegularIn T z)
    {q₂ : Set D.I} (J₂ : L.inherited.Parabolic (a j).levi q₂)
    (hz₂ : J₂.centralizer z ≤ (rationalPoints.map J₂.j).range)
    (mL : OrbitMeasure J₂.model (J₂.point z))
    (hm : mL.dt = m₀.dt.map (J₂.centralizerEquiv z hz).symm)
    (du : Measure (rationalPoints J₂.U)) [du.IsHaarMeasure]
    (hw : ∀ g, (Q' j).faceWeight (rationalPoints.map J.l g) = J₂.faceWeight g)
    (hq : ∀ p ∈ (rationalPoints.map J₂.Q.p).range, ∀ g g' : rationalPoints Y.C.G,
      (Q' j).heightVector (rationalPoints.map J.l p * g) -
          (Q' j).heightVector (rationalPoints.map J.l p * g') =
        (Q' j).heightVector g - (Q' j).heightVector g')
    (hp : ∀ x, J.heightVector x = t.heightProjection e (a j).levi T ((Q' j).heightVector x))
    {Z₁ : Residual s v} {U₁ : L.inherited.At Z₁} (j₁ : U₁.Inclusion U)
    (hj : ∀ x, rationalPoints.map j₁.j x = rationalPoints.map J.l x)
    (hc : Y₀.f.Restricts L.inherited.f (j₁.trans i).sub (j₁.trans i).j)
    {a' : CellMotion s t₀ v} (r : Inherited.Representative (j₁.trans i) a')
    (hD : J₂.Projects r.moved)
    {s₂ : Transport (a j).levi k} (L₂ : J₂.Slice s₂ a'.target d)
    [∀ q, Finite (s.grade a'.target q)] [Finite (s₂.grade a'.target d)]
    {w : D.X →ₗ[ℤ] ℤ} {c : ℕ} (M : J₂.RadicalMeasure r.moved w d c)
    (hw₀ : ∀ x : (a j).levi, w (D.datum.root x) = 0)
    (ψ₂ : s.flat e (a j).levi → Equiv.Perm (t₀.grade a'.target d) → s₂.grade a'.target d → ℂ)
    (hψ : ∀ g : r.moved.compact.K, ψ₂ (J₂.heightVector g.val) (r.inclusion.action d g) =
      s.radicalTest s₂ J₂.sub w a'.target d c
        ((Q' j).translatedKernelTest U i (t.heightProjection e (a j).levi T) ((a j).kernel t e)
          ψ (rationalPoints.map J.l r.n) (j₁.trans i).transport
          ((Q' j).heightVector (rationalPoints.map J.l r.n * (j₁.map (r.base g)).val))
          ((j₁.trans i).action d (r.base g)) ∘ (a'.move d).symm)) :
    (lieDiscriminantFactor F (J.point z) : ℂ) *
      ((J₂.leviMass U₁ r.n * J₂.radicalMass U₁ r.n du)⁻¹ •
        ∫ p, L.innerMean z hz Q' U i ψ j
          (J₂.orbitPoint z (J₂.unipotent p.2.1 * p.2.2 * r.n) p.1)
          ∂(mL.ν.prod (du.prod ((RationalLie.groupHaar L.inherited.base.model).restrict
            (r.moved.compact.K : Set (rationalPoints L.inherited.C.G)))))) =
      ((r.moved.volume / J₂.leviMass U₁ r.n : ℝ) : ℂ) *
        L₂.integral z hz₂ mL r.moved r.inclusion ψ₂ := by
  classical
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have := rationalPoint_locallyCompactSpace F J₂.U
  have := rationalPoint_secondCountableTopology F J₂.U
  have := rationalPoint_locallyCompactSpace F L.inherited.C.G
  have := rationalPoint_secondCountableTopology F L.inherited.C.G
  have := rationalPoint_locallyCompactSpace F J₂.L.G
  have := rationalPoint_secondCountableTopology F J₂.L.G
  have : LocallyCompactSpace (LeftQuotient (J₂.centralizer z)) :=
    leftQuotient_locallyCompactSpace _
  have : SecondCountableTopology (LeftQuotient (J₂.centralizer z)) :=
    Topology.IsOpenQuotientMap.secondCountableTopology (leftQuotient_isOpenQuotientMap _)
  have : mL.ν.Regular := mL.compatible.regular
  have : SFinite mL.ν := inferInstance
  have : SFinite (du.prod ((RationalLie.groupHaar L.inherited.base.model).restrict
      (r.moved.compact.K : Set (rationalPoints L.inherited.C.G)))) := inferInstance
  have hint := (L.innerTerm_eq_integral z hz Q' m₀ hcl U i ψ j).1
  have hF := J₂.integrable_cell z hz m₀ mL hm du r.moved hD r.n hint
  have hcl₂ : IsClosed (orbit (rationalPoints J₂.L.G) (J₂.point z)) := closed_orbit J₂ hreg
  have hmv := U₁.moves_of_graded r.moved r.integral r.graded d (fun _ => (0 : ℂ))
  have hrm : J₂.radicalMass U₁ r.n du = J₂.radicalMass r.moved 1 du :=
    J₂.radicalMass_moves hmv du
  let G : rationalPoints L.inherited.C.G → LeftQuotient (J₂.centralizer z) → ℂ := fun g x =>
    if hg : g ∈ r.moved.compact.K then
      (lieDiscriminantFactor F (J₂.point z) : ℂ) * ((J₂.weight z hz₂ g x : ℂ) *
        orbitFunction (rationalPoints J₂.L.G) (J₂.point z)
          (L₂.b.inflate L₂.range_eq (s.radicalTest s₂ J₂.sub w a'.target d c
            ((Q' j).translatedKernelTest U i (t.heightProjection e (a j).levi T)
              ((a j).kernel t e) ψ (rationalPoints.map J.l r.n) (j₁.trans i).transport
              ((Q' j).heightVector
                (rationalPoints.map J.l r.n * (j₁.map (r.base ⟨g, hg⟩)).val))
              ((j₁.trans i).action d (r.base ⟨g, hg⟩)) ∘ (a'.move d).symm))) x)
    else 0
  -- the radical integral at a point of the cell
  have hb : ∀ (x : LeftQuotient (J₂.centralizer z)) (g : r.moved.compact.K),
      (lieDiscriminantFactor F (J.point z) : ℂ) / J₂.radicalMass r.moved 1 du *
        ∫ ub, L.innerMean z hz Q' U i ψ j
          (J₂.orbitPoint z (J₂.unipotent ub * g.val * r.n) x) ∂du = G g.val x := by
    intro x g
    rw [L.radical_cell z hz Q' hr U i ψ j hreg J₂ hz₂ du hw hq hp j₁ hj hc r L₂ M hw₀ g x]
    simp only [G, dite_eq_left g.property]
  -- Fubini on the cell
  have hI : (lieDiscriminantFactor F (J.point z) : ℂ) / J₂.radicalMass r.moved 1 du *
      ∫ p, L.innerMean z hz Q' U i ψ j
          (J₂.orbitPoint z (J₂.unipotent p.2.1 * p.2.2 * r.n) p.1)
          ∂(mL.ν.prod (du.prod ((RationalLie.groupHaar L.inherited.base.model).restrict
            (r.moved.compact.K : Set (rationalPoints L.inherited.C.G))))) =
      ∫ x, ∫ g in (r.moved.compact.K : Set (rationalPoints L.inherited.C.G)), G g x
        ∂(RationalLie.groupHaar L.inherited.base.model) ∂mL.ν :=
    integral_prod_middle mL.ν du _ _ hF _ G fun x =>
      (ae_restrict_mem r.moved.compact.isOpen.measurableSet).mono fun g hg => hb x ⟨g, hg⟩
  -- the labels of the points of the moved compact
  let π : r.moved.compact.K → (LeftQuotient (J₂.centralizer z) → ℝ) ×
      (t.flat e (a j).levi × Equiv.Perm (t₀.grade v d)) := fun g =>
    (J₂.weight z hz₂ g.val,
      (Q' j).heightVector (rationalPoints.map J.l r.n * (j₁.map (r.base g)).val),
      (j₁.trans i).action d (r.base g))
  let Ψ : (LeftQuotient (J₂.centralizer z) → ℝ) × (t.flat e (a j).levi × Equiv.Perm (t₀.grade v d)) →
      LeftQuotient (J₂.centralizer z) → ℂ := fun A x =>
    (lieDiscriminantFactor F (J₂.point z) : ℂ) * ((A.1 x : ℂ) *
      orbitFunction (rationalPoints J₂.L.G) (J₂.point z)
        (L₂.b.inflate L₂.range_eq (s.radicalTest s₂ J₂.sub w a'.target d c
          ((Q' j).translatedKernelTest U i (t.heightProjection e (a j).levi T) ((a j).kernel t e)
            ψ (rationalPoints.map J.l r.n) (j₁.trans i).transport A.2.1 A.2.2 ∘
              (a'.move d).symm))) x)
  have hG : ∀ g : r.moved.compact.K, G g.val = Ψ (π g) := fun g => by
    funext x
    simp only [G, dite_eq_left g.property]
    rfl
  have hΨ : ∀ g : r.moved.compact.K, Integrable (Ψ (π g)) mL.ν := fun g =>
    (L₂.integrable_test z mL hcl₂ _ ((J₂.locallyConstant_weight z hz₂ g.val).comp
      (fun y : ℝ => (y : ℂ))) _).const_mul (lieDiscriminantFactor F (J₂.point z) : ℂ)
  have hπ : IsLocallyConstant π := by
    have hbase : Continuous (fun g : r.moved.compact.K => r.base g) :=
      ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
    have hcont : Continuous (fun y : U₁.compact.K =>
        rationalPoints.map J.l r.n * (j₁.map y).val) :=
      continuous_const.mul (continuous_subtype_val.comp j₁.continuous_map)
    have h2 : IsLocallyConstant (fun y : U₁.compact.K =>
        (Q' j).heightVector (rationalPoints.map J.l r.n * (j₁.map y).val)) :=
      ((Q' j).Q.locallyConstant_height.comp_continuous hcont).comp
        (LinearEquiv.ofBijective ((Q' j).L.eval t e) (Q' j).height).symm
    have h3 : IsLocallyConstant ((j₁.trans i).action d) := (j₁.trans i).locallyConstant_action d
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g => ?_
    have hn : ∀ᶠ y in nhds g, g.val⁻¹ * y.val ∈ L.inherited.base.model.integralPoints := by
      have ho : IsOpen (L.inherited.base.model.integralPoints :
          Set (rationalPoints L.inherited.C.G)) :=
        L.inherited.base.model.isOpen_integralPoints_localField
      have hc' : Continuous (fun y : r.moved.compact.K => g.val⁻¹ * y.val) :=
        continuous_const.mul continuous_subtype_val
      exact hc'.continuousAt.preimage_mem_nhds (ho.mem_nhds (by simp))
    filter_upwards [hn, (IsLocallyConstant.iff_eventually_eq _).mp (h2.comp_continuous hbase) g,
      (IsLocallyConstant.iff_eventually_eq _).mp (h3.comp_continuous hbase) g] with y hy h2y h3y
    exact Prod.ext (J₂.weight_eq_of_mem z hz₂ hy) (Prod.ext h2y h3y)
  have hS := integral_swap_labels (RationalLie.groupHaar L.inherited.base.model)
    r.moved.compact.isOpen r.moved.compact.isCompact π hπ mL.ν Ψ hΨ G hG
  -- the slice integral
  have hL2 : L₂.integral z hz₂ mL r.moved r.inclusion ψ₂ = r.moved.volume⁻¹ •
      ∫ g in (r.moved.compact.K : Set (rationalPoints L.inherited.C.G)), ∫ x, G g x ∂mL.ν
        ∂(RationalLie.groupHaar L.inherited.base.model) := by
    unfold Inherited.Parabolic.Slice.integral
    congr 1
    refine setIntegral_congr_fun r.moved.compact.isOpen.measurableSet fun g hg => ?_
    have hg' : g ∈ r.moved.compact.K := hg
    rw [dite_eq_left hg', hψ ⟨g, hg'⟩, L₂.shifted_eq]
    simp only [G, dite_eq_left hg']
    rw [integral_const_mul]
    rfl
  rw [hL2, hS.2, ← hI, hrm]
  have hvol : 0 < r.moved.volume := ENNReal.toReal_pos
    (r.moved.compact.isOpen.measure_pos (RationalLie.groupHaar L.inherited.base.model)
      ⟨1, r.moved.compact.K.one_mem⟩).ne' r.moved.compact.isCompact.measure_lt_top.ne
  exact cell_algebra (lieDiscriminantFactor F (J.point z) : ℂ) _ r.moved.volume _ _ hvol.ne'

end Slice

end Inherited.Parabolic

end Langlands.Endoscopy.Weighted.Facet
