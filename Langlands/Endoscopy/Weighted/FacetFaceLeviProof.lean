import Langlands.Endoscopy.Weighted.FacetFaceLeviLift
import Langlands.Endoscopy.Weighted.FacetChartDirection
import Langlands.Endoscopy.Weighted.FacetApartmentParabolic
import Langlands.Endoscopy.Weighted.FacetNestedChart

/-! # Face weights and heights restricted to the Levi of a face: the proof -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie
open Facet Plancherel

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

attribute [local instance] faceLeviRelativeMeas faceLeviRelativeBorel

namespace Facet.Transport.Restricts

variable {D : BasedDatum.{i,x,y}} {R T S U : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {s : Transport T k} {h : T ⊆ R}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters D}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

/-- Restricting the transport does not change the central vector with given values on the
rational characters of a chart. -/
theorem coe_ofBijective_symm (hr : t.Restricts s h) (M : Chart S P)
    (h₁ : Function.Bijective (M.eval t e)) (h₂ : Function.Bijective (M.eval s e))
    (z : rationalCharacters M.G →+ ℝ) :
    (((LinearEquiv.ofBijective (M.eval t e) h₁).symm z : t.flat e S) : V) =
      (((LinearEquiv.ofBijective (M.eval s e) h₂).symm z : s.flat e S) : V) := by
  have hw := funext hr.weight
  cases t
  cases s
  dsimp at hw
  subst_vars
  rfl

/-- Restricting the transport does not change the projection of a valuation height onto a
relative flat. -/
theorem coe_project [FiniteDimensional ℝ V] (hr : t.Restricts s h) (M : Chart S P)
    (h₁ : Function.Bijective (M.eval t e)) (h₂ : Function.Bijective (M.eval s e))
    (z : rationalCharacters M.G →+ ℝ) :
    ((M.project t e h₁ U z : t.relative e S U) : V) =
      ((M.project s e h₂ U z : s.relative e S U) : V) := by
  have hw := funext hr.weight
  cases t
  cases s
  dsimp at hw
  subst_vars
  rfl

omit [Finite k] in
/-- Two finite families in the relative flats of a transport and of its restriction with the
same set of values in `V` have the same Arthur weight. -/
theorem arthurWeight_eq [FiniteDimensional ℝ V] (hr : t.Restricts s h) {ι₁ ι₂ : Type*}
    [Finite ι₁] [Finite ι₂] (f₁ : ι₁ → t.relative e S U) (f₂ : ι₂ → s.relative e S U)
    (hf : Set.range (fun a => (f₁ a : V)) = Set.range (fun b => (f₂ b : V))) :
    arthurWeight volume f₁ = arthurWeight volume f₂ := by
  have hw := funext hr.weight
  cases t
  cases s
  dsimp at hw
  subst_vars
  have hrange : Set.range f₁ = Set.range f₂ := by
    apply Set.image_injective.mpr Subtype.val_injective
    rw [← Set.range_comp, ← Set.range_comp]
    exact hf
  unfold arthurWeight
  rw [hrange]
  rfl

end Facet.Transport.Restricts

namespace LocalParabolic

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {B : IntegralModel ↥𝒪[F] F G} {i : M ⟶ G}

/-- The height of the identity is zero. -/
theorem height_one (C : LocalParabolic B i) : C.height 1 = 0 := by
  rw [C.height_eq 1 1 (by rw [map_one, inv_one, mul_one]; exact B.integralPoints.one_mem),
    map_one, Facet.valuationHeight_one]

end LocalParabolic

/-- Ranges of subgroups are compared after composing with a monomorphism. -/
theorem SubgroupFunctor.range_le_of_comp_mono {S : Scheme.{u}} {H₁ H₂ G H : GroupScheme S}
    {f : H₁ ⟶ G} {g : H₂ ⟶ G} (j : G ⟶ H) [Mono j.hom.hom]
    (hle : SubgroupFunctor.range (f ≫ j) ≤ SubgroupFunctor.range (g ≫ j)) :
    SubgroupFunctor.range f ≤ SubgroupFunctor.range g := by
  intro X x hx
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  have hm : (y ≫ f.hom.hom) ≫ j.hom.hom ∈ (SubgroupFunctor.range (f ≫ j)).carrier X :=
    SubgroupFunctor.mem_range.mpr ⟨y, by simp only [Grp.comp_hom_hom, Category.assoc]⟩
  obtain ⟨z, hz⟩ := SubgroupFunctor.mem_range.mp (hle X hm)
  refine SubgroupFunctor.mem_range.mpr ⟨z, (cancel_mono j.hom.hom).mp ?_⟩
  simpa only [Grp.comp_hom_hom, Category.assoc] using hz

namespace Facet.Inherited.Parabolic

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v₀ : ToralPoint D ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P}

omit [FiniteDimensional ℝ V] in
/-- The Levi of a parabolic `K` whose Levi roots lie in those of `J` lies in the Levi of `J`. -/
theorem exists_levi_factor (J : Y.Parabolic T q) {T' q' : Set D.I} (K : Y.Parabolic T' q')
    (hT : T' ⊆ T) : ∃ κ : K.L.G ⟶ J.L.G, κ ≫ J.l = K.l := by
  obtain ⟨ψ, w, hw, -, hc⟩ := J.restricts.exists_direction J.Q
  have hle : SubgroupFunctor.range K.l ≤ SubgroupFunctor.range J.l := by
    rw [← hc]
    exact K.restricts.le_centralizer hw fun a =>
      (J.restricts.pairing_eq_zero_iff hw hc ⟨a.val, K.sub a.2⟩).mpr (hT a.2)
  have : Mono J.l.hom.hom := J.restricts.closed.mono_overHom
  have : Mono K.l.hom.hom := K.restricts.closed.mono_overHom
  exact SubgroupFunctor.exists_factor_of_range_le hle

omit [FiniteDimensional ℝ V] in
/-- Left translation by a point of the parabolic adds the height vector of that point. -/
theorem heightVector_map_mul (K : Y.Parabolic T q) (y : rationalPoints K.Q.P)
    (g : rationalPoints Y.C.G) :
    K.heightVector (rationalPoints.map K.Q.p y * g) =
      K.heightVector (rationalPoints.map K.Q.p y) + K.heightVector g := by
  have : IsAffineHom Y.C.G.X.hom := Y.C.redG.isAffineHom
  have h1 : K.Q.height (rationalPoints.map K.Q.p y) =
      valuationHeight K.L.G (rationalPoints.map K.Q.retract y) := by
    simpa only [mul_one, K.Q.height_one, add_zero] using K.Q.height_map_mul y 1
  unfold heightVector
  rw [← map_add, K.Q.height_map_mul, h1]

omit [FiniteDimensional ℝ V] in
/-- The Lie algebra of `Q' ∩ L`, for `Q'` a parabolic with roots `q'` and Levi roots in those of
the Levi `L` of `J`, is cut out in the apartment coordinates of `L` by the roots `q' ∩ T`. -/
theorem lie_inf (J : Y.Parabolic T q) {T' q' : Set D.I} (K : Y.Parabolic T' q')
    {P' : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom P'.X.hom] (p' : P' ⟶ J.L.G)
    (hp' : IsParabolicSubgroup p')
    (hP : SubgroupFunctor.range (p' ≫ J.l) =
      SubgroupFunctor.range J.l ⊓ SubgroupFunctor.range K.Q.p)
    (X : ToralPoint D (SeparableClosure F)) (z : T → SeparableClosure F) :
    J.L.expand (X, z) ∈ LinearMap.range (Lie.targetMapLinear p' (SeparableClosure F)) ↔
      ∀ a : T, a.val ∉ q' ∩ T → z a = 0 := by
  have : IsAffineHom Y.C.G.X.hom := Y.C.redG.isAffineHom
  have : IsAffineHom J.L.G.X.hom := J.L.redG.isAffineHom
  have : IsAffineHom K.Q.P.X.hom := K.affineQ
  have : Mono J.l.hom.hom := J.restricts.closed.mono_overHom
  have : IsClosedImmersion p'.hom.hom.left := hp'.isClosedSubgroup
  have : IsClosedImmersion J.l.hom.hom.left := J.restricts.closed
  have hc : IsClosedSubgroup (p' ≫ J.l) := by
    change IsClosedImmersion (p'.hom.hom.left ≫ J.l.hom.hom.left)
    infer_instance
  have hrep : (SubgroupFunctor.range (p' ≫ J.l)).IsRepresentedBy (p' ≫ J.l) :=
    ⟨hc.mono_overHom, rfl⟩
  have hrepJ : (SubgroupFunctor.range J.l).IsRepresentedBy J.l := ⟨inferInstance, rfl⟩
  have hrepK : (SubgroupFunctor.range K.Q.p).IsRepresentedBy K.Q.p :=
    ⟨K.Q.parabolic.isClosedSubgroup.mono_overHom, rfl⟩
  have hinj := Lie.targetMapLinear_injective J.l (SeparableClosure F)
  have h1 : J.L.expand (X, z) ∈ LinearMap.range (Lie.targetMapLinear p' (SeparableClosure F)) ↔
      Lie.targetMapLinear J.l (SeparableClosure F) (J.L.expand (X, z)) ∈
        LinearMap.range (Lie.targetMapLinear (p' ≫ J.l) (SeparableClosure F)) := by
    rw [Lie.targetMapLinear_comp, LinearMap.range_comp, Submodule.mem_map]
    constructor
    · exact fun h => ⟨_, h, rfl⟩
    · rintro ⟨w, hw, he⟩
      rwa [hinj he] at hw
  rw [h1, mem_range_of_represented_iff hrep, hP]
  change _ ∈ (SubgroupFunctor.range J.l).carrier _ ∧
    _ ∈ (SubgroupFunctor.range K.Q.p).carrier _ ↔ _
  rw [← mem_range_of_represented_iff hrepJ, ← mem_range_of_represented_iff hrepK,
    J.restricts.expand, K.lie]
  refine (and_iff_right ?_).trans ?_
  · rw [← J.restricts.expand]
    exact LinearMap.mem_range_self _ _
  constructor
  · intro hz a ha
    have hza := hz ⟨a.val, J.sub a.2⟩ fun hq => ha ⟨hq, a.2⟩
    simpa only [insertRoots, dite_eq_left a.2] using hza
  · intro hz a ha
    unfold insertRoots
    split_ifs with haT
    · exact hz ⟨a.val, haT⟩ fun hq => ha hq.1
    · rfl

omit [FiniteDimensional ℝ V] in
/-- Every chamber of `G` inside a parabolic `Q'` meets the Levi of `J` in a chamber of the slice
inside `Q' ∩ L` with the same height on the Levi. -/
theorem exists_levi_chamber {s : Transport T k} {v : ToralPoint D ℚ} {d : ℚ}
    (J : Y.Parabolic T q) (L : J.Slice s v d) {T' q' : Set D.I} (K : Y.Parabolic T' q')
    {P' : GroupScheme (Spec (CommRingCat.of F))} {p' : P' ⟶ J.L.G}
    (hP : SubgroupFunctor.range (p' ≫ J.l) =
      SubgroupFunctor.range J.l ⊓ SubgroupFunctor.range K.Q.p)
    (a : K.Chambers) (g : rationalPoints J.L.G) :
    ∃ b, SubgroupFunctor.range (L.parabolics.chart b).p ≤ SubgroupFunctor.range p' ∧
      (L.parabolics.chart b).height g =
        (Y.parabolics.chart a.val).height (rationalPoints.map J.l g) := by
  have : Mono J.l.hom.hom := J.restricts.closed.mono_overHom
  obtain ⟨b, hb, hle⟩ := J.exists_slice_chamber L a.val g
  refine ⟨b, SubgroupFunctor.range_le_of_comp_mono J.l ?_, hb⟩
  rw [hP]
  exact fun X x hx => ⟨SubgroupFunctor.range_le_of_factor _ rfl X hx, a.property X (hle X hx)⟩

omit [FiniteDimensional ℝ V] in
/-- Every chamber of the slice inside `Q' ∩ L` lifts to a chamber of `G` inside `Q'` with the same
height on the Levi, namely `(C ∩ L')·U_{Q'}`. -/
theorem exists_chamber_of_levi {s : Transport T k} {v : ToralPoint D ℚ} {d : ℚ}
    (J : Y.Parabolic T q) (L : J.Slice s v d) {T' q' : Set D.I} (K : Y.Parabolic T' q')
    {κ : K.L.G ⟶ J.L.G} (hκ : κ ≫ J.l = K.l)
    {P' Wr UK : GroupScheme (Spec (CommRingCat.of F))} {p' : P' ⟶ J.L.G} {l' : K.L.G ⟶ P'}
    {r' : Wr ⟶ P'} (hp' : IsParabolicSubgroup p') (hl' : IsRationalLeviSubgroup l')
    (hr' : LeviSubgroup.IsGeometricUnipotentRadical r') (hlp : l' ≫ p' = κ)
    {rK : UK ⟶ K.Q.P} (hrK : LeviSubgroup.IsGeometricUnipotentRadical rK)
    (hmulK : IsIso (subgroupMultiplication K.Q.l rK))
    (hN : SubgroupFunctor.range (r' ≫ p' ≫ J.l) ≤ SubgroupFunctor.range (rK ≫ K.Q.p))
    (hdec : ∀ (X : Over (Spec (CommRingCat.of F))) (y : X ⟶ P'.X),
      ∃ (m : X ⟶ K.L.G.X) (u : X ⟶ Wr.X), y = (m ≫ l'.hom.hom) * (u ≫ r'.hom.hom))
    (b : Fin (L.parabolics.n + 1))
    (hb : SubgroupFunctor.range (L.parabolics.chart b).p ≤ SubgroupFunctor.range p')
    (g : rationalPoints J.L.G) :
    ∃ a : K.Chambers, (Y.parabolics.chart a.val).height (rationalPoints.map J.l g) =
      (L.parabolics.chart b).height g := by
  let C := L.parabolics.chart b
  have : IsAffineHom Y.C.G.X.hom := Y.C.redG.isAffineHom
  have : IsAffineHom J.L.G.X.hom := J.L.redG.isAffineHom
  have : Mono J.l.hom.hom := J.restricts.closed.mono_overHom
  have : IsAffineHom P'.X.hom := hl'.isAffineHom
  have : Smooth P'.X.hom := hp'.smooth
  have : ConnectedSpace P'.X.left := hl'.connectedSpace
  have : IsAffineHom K.Q.P.X.hom := K.Q.levi.isAffineHom
  have : Smooth K.Q.P.X.hom := K.Q.parabolic.smooth
  have : ConnectedSpace K.Q.P.X.left := K.Q.levi.connectedSpace
  have : Mono p'.hom.hom := hp'.isClosedSubgroup.mono_overHom
  have : Mono C.p.hom.hom := C.parabolic.isClosedSubgroup.mono_overHom
  have : Mono K.Q.p.hom.hom := K.Q.parabolic.isClosedSubgroup.mono_overHom
  have : Mono (l' ≫ p').hom.hom := by
    have : Mono (κ.hom.hom ≫ J.l.hom.hom) := by
      rw [← Grp.comp_hom_hom, hκ]
      exact K.restricts.closed.mono_overHom
    rw [hlp]
    exact mono_of_mono _ J.l.hom.hom
  have hjK : K.j ≫ κ = J.j := by
    have hJ : (SubgroupFunctor.range J.l).IsRepresentedBy J.l := ⟨inferInstance, rfl⟩
    apply hJ.hom_ext
    rw [Category.assoc, hκ, K.inclusion, J.inclusion]
  obtain ⟨T₀, i₀, hi₀, c₀, hc₀⟩ := GroupScheme.ParabolicLeviTorus.exists_maximalSplitTorus_factor
    GroupScheme.parabolicDynamic J.L.redG C.parabolic C.levi
  obtain ⟨P'', p'', l'', hp'', hl'', hlp'', hP''⟩ := exists_parabolic_inf_levi J.L.redG hp' hl'
    C.parabolic C.levi K.j (by rw [hlp, hjK, C.inclusion]) hi₀ c₀ hc₀
  obtain ⟨V₀, u₀, hu₀, hmul₀⟩ := hl''.exists_unipotentRadical
  obtain ⟨R₀, W₀, pR, nR, rR, hpR, hnR, -, -, he, hRQ, hint⟩ :=
    Langlands.Aubert.General.RepresentedParabolic.leviParabolicExtension F Y.C.G Y.C.redG
      K.Q.P K.L.G UK K.Q.p K.Q.l rK K.Q.parabolic K.Q.levi hrK hmulK P'' Y.M.G V₀ p'' l'' u₀
      hp'' hl'' hu₀ hmul₀
  have hY : nR ≫ pR = Y.i := by
    rw [he, K.Q.inclusion, ← Category.assoc, hlp'', K.inclusion]
  obtain ⟨a, ha⟩ := Y.parabolics.complete R₀ pR nR hpR hnR hY
  refine ⟨⟨a, ha.le.trans hRQ⟩, ?_⟩
  have hCR : SubgroupFunctor.range (C.p ≫ J.l) ≤
      SubgroupFunctor.range (Y.parabolics.chart a).p := by
    rw [ha]
    have : Mono pR.hom.hom := hpR.isClosedSubgroup.mono_overHom
    obtain ⟨φC, hφC⟩ := SubgroupFunctor.exists_factor_of_range_le hb
    obtain ⟨φR, hφR⟩ := SubgroupFunctor.exists_factor_of_range_le hRQ
    have hUC := range_normalUnipotent_le_nestedParabolic C.p p' φC r' C.parabolic
      hp'.isClosedSubgroup hφC hr'
    have hUR := range_normalUnipotent_le_nestedParabolic pR K.Q.p φR rK hpR
      K.Q.parabolic.isClosedSubgroup hφR hrK
    intro X x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    obtain ⟨m, u, hmu⟩ := hdec X (y ≫ φC.hom.hom)
    obtain ⟨c₁, hc₁⟩ := SubgroupFunctor.mem_range.mp
      (hUC X (SubgroupFunctor.mem_range.mpr ⟨u, rfl⟩))
    have hm : m ≫ l'.hom.hom ∈ (SubgroupFunctor.range φC).carrier X := by
      have h1 : m ≫ l'.hom.hom = (y ≫ φC.hom.hom) * (u ≫ r'.hom.hom)⁻¹ := by
        rw [hmu, mul_inv_cancel_right]
      rw [h1]
      exact ((SubgroupFunctor.range φC).carrier X).mul_mem (SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩)
        (((SubgroupFunctor.range φC).carrier X).inv_mem (SubgroupFunctor.mem_range.mpr ⟨c₁, hc₁⟩))
    obtain ⟨c₂, hc₂⟩ := SubgroupFunctor.mem_range.mp hm
    have hm2 : m ≫ (l' ≫ p').hom.hom ∈ (SubgroupFunctor.range (p'' ≫ l' ≫ p')).carrier X := by
      rw [hP'']
      refine ⟨SubgroupFunctor.mem_range.mpr ⟨m, rfl⟩, SubgroupFunctor.mem_range.mpr ⟨c₂, ?_⟩⟩
      rw [← hφC]
      simp only [Grp.comp_hom_hom, ← Category.assoc, hc₂]
    obtain ⟨m'', hm''⟩ := SubgroupFunctor.mem_range.mp hm2
    have hm3 : m'' ≫ p''.hom.hom = m := by
      apply (cancel_mono (l' ≫ p').hom.hom).mp
      rw [Category.assoc, ← Grp.comp_hom_hom, hm'']
    have hx : y ≫ (C.p ≫ J.l).hom.hom =
        (m ≫ (l' ≫ p' ≫ J.l).hom.hom) * (u ≫ (r' ≫ p' ≫ J.l).hom.hom) := by
      rw [← hφC]
      simp only [Grp.comp_hom_hom, Category.assoc]
      rw [← Category.assoc y, hmu, MonObj.mul_comp]
      simp only [Category.assoc]
    rw [hx]
    refine ((SubgroupFunctor.range pR).carrier X).mul_mem ?_ ?_
    · have h1 : m ≫ (l' ≫ p' ≫ J.l).hom.hom = m'' ≫ (p'' ≫ K.Q.l ≫ K.Q.p).hom.hom := by
        rw [K.Q.inclusion, ← Category.assoc l', hlp, hκ, ← hm3]
        simp only [Grp.comp_hom_hom, Category.assoc]
      rw [h1]
      have h2 : SubgroupFunctor.range (p'' ≫ K.Q.l ≫ K.Q.p) ≤ SubgroupFunctor.range pR := by
        rw [hint]
        exact fun _ _ hz => hz.2
      exact h2 X (SubgroupFunctor.mem_range.mpr ⟨m'', rfl⟩)
    · have h3 : SubgroupFunctor.range (rK ≫ K.Q.p) ≤ SubgroupFunctor.range pR := by
        intro X z hz
        obtain ⟨v, rfl⟩ := SubgroupFunctor.mem_range.mp hz
        obtain ⟨w, hw⟩ := SubgroupFunctor.mem_range.mp (hUR X (SubgroupFunctor.mem_range.mpr ⟨v, rfl⟩))
        refine SubgroupFunctor.mem_range.mpr ⟨w, ?_⟩
        rw [← hφR]
        simp only [Grp.comp_hom_hom, ← Category.assoc, hw]
      exact h3 X (hN X (SubgroupFunctor.mem_range.mpr ⟨u, rfl⟩))
  exact (C.height_eq_of_range_le _ J.l J.inclusion hCR J.compact.le g).symm

/-- **The parabolic `Q' ∩ L` of the Levi.** For a parabolic `K` of `G` whose Levi roots lie in
those of `J`, the intersection of `K` with the Levi of `J` is a parabolic of the ambient datum of
the slice with the same face weight and height on the Levi, and left translation by its points
shifts the height of `K` by their height in the Levi. -/
theorem exists_levi_parabolic {s : Transport T k} {v : ToralPoint D ℚ} {d : ℚ}
    (J : Y.Parabolic T q) (L : J.Slice s v d) {T' q' : Set D.I} (K : Y.Parabolic T' q')
    (hT : T' ⊆ T) :
    ∃ J₂ : L.inherited.Parabolic T' (q' ∩ T),
      (∀ g : rationalPoints J.L.G,
        K.faceWeight (rationalPoints.map J.l g) = J₂.faceWeight g) ∧
      (∀ g : rationalPoints J.L.G,
        (K.heightVector (rationalPoints.map J.l g) : V) = (J₂.heightVector g : V)) ∧
      ∀ (b : rationalPoints J₂.Q.P) (g : rationalPoints Y.C.G),
        (K.heightVector (rationalPoints.map J.l (rationalPoints.map J₂.Q.p b) * g) : V) =
          (J₂.heightVector (rationalPoints.map J₂.Q.p b) : V) + (K.heightVector g : V) := by
  have : IsAffineHom Y.C.G.X.hom := Y.C.redG.isAffineHom
  have : IsAffineHom J.L.G.X.hom := J.L.redG.isAffineHom
  have : Mono J.l.hom.hom := J.restricts.closed.mono_overHom
  obtain ⟨κ, hκ⟩ := J.exists_levi_factor K hT
  have hjK : K.j ≫ κ = J.j := by
    have hJ : (SubgroupFunctor.range J.l).IsRepresentedBy J.l := ⟨inferInstance, rfl⟩
    apply hJ.hom_ext
    rw [Category.assoc, hκ, K.inclusion, J.inclusion]
  obtain ⟨UK, rK, hrK, hmulK⟩ := K.Q.levi.exists_unipotentRadical
  let E := Y.parabolics.chart 0
  obtain ⟨T₀, i₀, hi₀, c₀, hc₀⟩ := GroupScheme.ParabolicLeviTorus.exists_maximalSplitTorus_factor
    GroupScheme.parabolicDynamic Y.C.redG E.parabolic E.levi
  have hc : (c₀ ≫ K.j) ≫ K.Q.l ≫ K.Q.p = i₀ := by
    rw [K.Q.inclusion, Category.assoc, K.inclusion, ← hc₀, E.inclusion]
  obtain ⟨P', Wr, p', l', r', hp', hl', hr', hlp, hP, hN, hdec⟩ :=
    exists_parabolic_inf_levi_radical Y.C.redG J.Q.parabolic J.Q.levi K.Q.parabolic K.Q.levi
      hrK hmulK κ (by rw [J.Q.inclusion, hκ, K.Q.inclusion]) hi₀ (c₀ ≫ K.j) hc
  rw [J.Q.inclusion] at hP hN
  have : IsAffineHom P'.X.hom := hp'.isClosedSubgroup.isAffineHom
  have : IsAffineHom Wr.X.hom := hr'.1.isClosedSubgroup.isAffineHom
  have : IsAffine Wr.X.left := isAffine_of_isAffineHom Wr.X.hom
  have : Smooth Wr.X.hom := hr'.1.smooth
  have hcov := (L.parabolics.enlarge J.L.redG p' l' hp' hl'
    (SubgroupFunctor.range_le_of_factor K.j (by rw [hlp, hjK]))).covering
  let Q₂ : LocalParabolic L.inherited.base.model κ := ⟨P', p', l', hp', hl', hlp, hcov⟩
  let J₂ : L.inherited.Parabolic T' (q' ∩ T) := {
    contains := K.contains
    sub := hT
    roots := Set.inter_subset_right
    L := K.L
    j := K.j
    l := κ
    inclusion := hjK
    restricts := J.restricts.of_comp K.restricts hT hκ
    retains := K.retains
    Q := Q₂
    affineQ := hp'.isClosedSubgroup.isAffineHom
    lie := J.lie_inf K p' hp' hP
    U := Wr
    u := r'
    radical := hr'.1
    model := K.model
    compact := by
      show K.model.integralPoints = J.model.integralPoints.comap (rationalPoints.map κ)
      rw [K.compact, J.compact, Subgroup.comap_comap, ← hκ]
      ext x
      simp only [Subgroup.mem_comap, MonoidHom.coe_comp, Function.comp_apply,
        rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
    height := L.restriction.bijective_eval K.height }
  have hQle : SubgroupFunctor.range (p' ≫ J.l) ≤ SubgroupFunctor.range K.Q.p :=
    fun X x hx => (hP.le X hx).2
  have hNle : SubgroupFunctor.range (r' ≫ p' ≫ J.l) ≤ SubgroupFunctor.range (rK ≫ K.Q.p) :=
    fun X x hx => (hN.le X hx).2
  have hheight (g : rationalPoints J.L.G) :
      Q₂.height g = K.Q.height (rationalPoints.map J.l g) :=
    Q₂.height_eq_of_range_le K.Q J.l hκ hQle J.compact.le g
  have h2b (g : rationalPoints J.L.G) :
      (K.heightVector (rationalPoints.map J.l g) : V) = (J₂.heightVector g : V) := by
    show ((LinearEquiv.ofBijective (K.L.eval t e) K.height).symm
        (K.Q.height (rationalPoints.map J.l g)) : V) =
      ((LinearEquiv.ofBijective (K.L.eval s e) (L.restriction.bijective_eval K.height)).symm
        (Q₂.height g) : V)
    rw [hheight g]
    exact L.restriction.coe_ofBijective_symm K.L K.height _ _
  refine ⟨J₂, ?_, h2b, ?_⟩
  · intro g
    rw [faceWeight_eq_hull, faceWeight_eq_hull]
    apply L.restriction.arthurWeight_eq
    apply le_antisymm
    · rintro _ ⟨a, rfl⟩
      obtain ⟨b, hb, he⟩ := J.exists_levi_chamber L K hP a g
      refine ⟨⟨b, hb⟩, ?_⟩
      show ((Y.M.project s e (L.restriction.bijective_eval Y.height) T'
          (-(L.parabolics.chart b).height g) : s.relative e S T') : V) =
        ((Y.M.project t e Y.height T'
          (-(Y.parabolics.chart a.val).height (rationalPoints.map J.l g)) : t.relative e S T') : V)
      rw [he]
      exact (L.restriction.coe_project Y.M Y.height _ _).symm
    · rintro _ ⟨b, rfl⟩
      obtain ⟨a, ha⟩ := J.exists_chamber_of_levi L K hκ hp' hl' hr' hlp hrK hmulK hNle hdec
        b.val b.property g
      refine ⟨a, ?_⟩
      show ((Y.M.project t e Y.height T'
          (-(Y.parabolics.chart a.val).height (rationalPoints.map J.l g)) : t.relative e S T') : V) =
        ((Y.M.project s e (L.restriction.bijective_eval Y.height) T'
          (-(L.parabolics.chart b.val).height g) : s.relative e S T') : V)
      rw [ha]
      exact L.restriction.coe_project Y.M Y.height _ _
  · intro b g
    have : Mono p'.hom.hom := hp'.isClosedSubgroup.mono_overHom
    have : Mono K.Q.p.hom.hom := K.Q.parabolic.isClosedSubgroup.mono_overHom
    have : Mono (p' ≫ J.l).hom.hom := by
      rw [Grp.comp_hom_hom]
      infer_instance
    obtain ⟨φ, hφ⟩ := SubgroupFunctor.exists_factor_of_range_le hQle
    have hmap : rationalPoints.map J.l (rationalPoints.map p' b) =
        rationalPoints.map K.Q.p (rationalPoints.map φ b) := by
      simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, hφ]
    change (K.heightVector (rationalPoints.map J.l (rationalPoints.map p' b) * g) : V) =
      (J₂.heightVector (rationalPoints.map p' b) : V) + (K.heightVector g : V)
    rw [← h2b, hmap, K.heightVector_map_mul, Submodule.coe_add]

end Facet.Inherited.Parabolic

namespace Facet

/-- **Face weights and heights on the Levi of a face** (Waldspurger 2009, §5.3). -/
theorem faceLeviStatement : FaceLeviStatement.{i,x,y,r,u,w} := by
  intro D I R S T q k _ _ F _ _ _ _ A B P V _ _ _ e W t s v₀ v d N _ _ _ _ Y J L
  exact ⟨fun g => J.faceWeight_map_levi L g, fun K hT => J.exists_levi_parabolic L K hT,
    fun q₁ i₁ hq hi => J.leviLifts q₁ i₁ hq hi⟩

end Facet

end Langlands.Endoscopy.Weighted
