import Langlands.Endoscopy.Weighted.FacetFaceLevi
import Langlands.Endoscopy.Weighted.FacetFaceRadical
import Langlands.Representation.Exponents.LeviParabolicExtensionProof
import Langlands.Representation.Exponents.ArbitraryParabolicLeviReparametrization
import Langlands.GroupScheme.Rational.ParabolicLeviIntersectionProof
import Langlands.GroupScheme.Rational.ParabolicLeviTorusConjugation
import Langlands.GroupScheme.Rational.MinimalPseudoParabolicRangeReduction

/-! # Lifting parabolics of the Levi of a face -/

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

section Intersection

variable {k : Type u} [Field k]

/-- **A parabolic of `G` meets a Levi in a parabolic.** Let `M` be a rational Levi of a
parabolic `P` of a connected reductive `G`, and `Q` a parabolic of `G` with rational Levi `N`
contained in `M` and containing a maximal split torus of `G`. Then `Q ∩ M` is a parabolic of `M`
with rational Levi `N`. -/
theorem exists_parabolic_inf_levi {G P M Q N : GroupScheme (Spec (CommRingCat.of k))}
    (hG : IsConnectedReductive G) {p : P ⟶ G} {l : M ⟶ P} (hp : IsParabolicSubgroup p)
    (hl : IsRationalLeviSubgroup l) {q : Q ⟶ G} {n : N ⟶ Q} (hq : IsParabolicSubgroup q)
    (hn : IsRationalLeviSubgroup n) (j : N ⟶ M) (hj : j ≫ l ≫ p = n ≫ q)
    {T : CommGroupScheme (Spec (CommRingCat.of k))} {i : T.toGrp ⟶ G}
    (hi : IsMaximalSplitTorus i) (c : T.toGrp ⟶ N) (hc : c ≫ n ≫ q = i) :
    ∃ (P' : GroupScheme (Spec (CommRingCat.of k))) (p' : P' ⟶ M) (l' : N ⟶ P'),
      IsParabolicSubgroup p' ∧ IsRationalLeviSubgroup l' ∧ l' ≫ p' = j ∧
      SubgroupFunctor.range (p' ≫ l ≫ p) =
        SubgroupFunctor.range (l ≫ p) ⊓ SubgroupFunctor.range q := by
  obtain ⟨U, rQ, hrQ, hmulQ⟩ := hn.exists_unipotentRadical
  obtain ⟨P', M', N', p', l', r', hp', -, hl', -, hP, hM, -⟩ :=
    representedParabolicLeviIntersection k G hG P M Q N U p l hp hl q n rQ hq hn hrQ hmulQ T i
      hi ⟨c ≫ j, by rw [Category.assoc, hj, hc]⟩ ⟨c, hc⟩
  have : IsClosedImmersion p.hom.hom.left := hp.isClosedSubgroup
  have : IsClosedImmersion l.hom.hom.left := hl.isClosedSubgroup
  have : IsClosedImmersion q.hom.hom.left := hq.isClosedSubgroup
  have : IsClosedImmersion n.hom.hom.left := hn.isClosedSubgroup
  have : IsClosedImmersion p'.hom.hom.left := hp'.isClosedSubgroup
  have : IsClosedImmersion l'.hom.hom.left := hl'.isClosedSubgroup
  have hlp : IsClosedSubgroup (l ≫ p) := by
    change IsClosedImmersion (l.hom.hom.left ≫ p.hom.hom.left)
    infer_instance
  have hnq : IsClosedSubgroup (n ≫ q) := by
    change IsClosedImmersion (n.hom.hom.left ≫ q.hom.hom.left)
    infer_instance
  have hlplp : IsClosedSubgroup (l' ≫ p' ≫ l ≫ p) := by
    change IsClosedImmersion (l'.hom.hom.left ≫ p'.hom.hom.left ≫ l.hom.hom.left ≫
      p.hom.hom.left)
    infer_instance
  have : Mono (l ≫ p).hom.hom := hlp.mono_overHom
  have hle : SubgroupFunctor.range (n ≫ q) ≤ SubgroupFunctor.range (l ≫ p) := by
    rw [← hj]
    exact SubgroupFunctor.range_le_of_factor j rfl
  have hinf : SubgroupFunctor.range (l ≫ p) ⊓ SubgroupFunctor.range (n ≫ q) =
      SubgroupFunctor.range (n ≫ q) :=
    le_antisymm (fun _ _ hx => hx.2) (fun T _ hx => ⟨hle T hx, hx⟩)
  rw [hinf] at hM
  let e := hlplp.sourceIsoOfRangeEq hnq hM
  have he : e.hom ≫ n ≫ q = l' ≫ p' ≫ l ≫ p := hlplp.sourceIsoOfRangeEq_hom_comp hnq hM
  refine ⟨P', p', e.inv ≫ l', hp', hl'.iso_comp e.symm, ?_, hP⟩
  have hD : (SubgroupFunctor.range (l ≫ p)).IsRepresentedBy (l ≫ p) := ⟨inferInstance, rfl⟩
  apply hD.hom_ext
  rw [Category.assoc, Category.assoc, ← he, Iso.inv_hom_id_assoc, hj]

/-- **The radical of `Q ∩ M`.** In the situation of `exists_parabolic_inf_levi`, let `U_Q` be a
unipotent radical of `Q` complementary to `N`. Then `Q ∩ M` has a unipotent radical `U'` whose
image in `G` is `M ∩ U_Q`, and every point of `Q ∩ M` is the product of a point of `N` and a point
of `U'`. -/
theorem exists_parabolic_inf_levi_radical {G P M Q N U : GroupScheme (Spec (CommRingCat.of k))}
    (hG : IsConnectedReductive G) {p : P ⟶ G} {l : M ⟶ P} (hp : IsParabolicSubgroup p)
    (hl : IsRationalLeviSubgroup l) {q : Q ⟶ G} {n : N ⟶ Q} (hq : IsParabolicSubgroup q)
    (hn : IsRationalLeviSubgroup n) {rQ : U ⟶ Q}
    (hrQ : LeviSubgroup.IsGeometricUnipotentRadical rQ)
    (hmulQ : IsIso (subgroupMultiplication n rQ)) (j : N ⟶ M) (hj : j ≫ l ≫ p = n ≫ q)
    {T : CommGroupScheme (Spec (CommRingCat.of k))} {i : T.toGrp ⟶ G}
    (hi : IsMaximalSplitTorus i) (c : T.toGrp ⟶ N) (hc : c ≫ n ≫ q = i) :
    ∃ (P' W : GroupScheme (Spec (CommRingCat.of k))) (p' : P' ⟶ M) (l' : N ⟶ P')
      (r' : W ⟶ P'),
      IsParabolicSubgroup p' ∧ IsRationalLeviSubgroup l' ∧
      LeviSubgroup.IsGeometricUnipotentRadical r' ∧ l' ≫ p' = j ∧
      SubgroupFunctor.range (p' ≫ l ≫ p) =
        SubgroupFunctor.range (l ≫ p) ⊓ SubgroupFunctor.range q ∧
      SubgroupFunctor.range (r' ≫ p' ≫ l ≫ p) =
        SubgroupFunctor.range (l ≫ p) ⊓ SubgroupFunctor.range (rQ ≫ q) ∧
      ∀ (X : Over (Spec (CommRingCat.of k))) (y : X ⟶ P'.X),
        ∃ (m : X ⟶ N.X) (u : X ⟶ W.X), y = (m ≫ l'.hom.hom) * (u ≫ r'.hom.hom) := by
  obtain ⟨P', M', N', p', l', r', hp', hr', hl', hmul', hP, hM, hN⟩ :=
    representedParabolicLeviIntersection k G hG P M Q N U p l hp hl q n rQ hq hn hrQ hmulQ T i
      hi ⟨c ≫ j, by rw [Category.assoc, hj, hc]⟩ ⟨c, hc⟩
  have : IsClosedImmersion p.hom.hom.left := hp.isClosedSubgroup
  have : IsClosedImmersion l.hom.hom.left := hl.isClosedSubgroup
  have : IsClosedImmersion q.hom.hom.left := hq.isClosedSubgroup
  have : IsClosedImmersion n.hom.hom.left := hn.isClosedSubgroup
  have : IsClosedImmersion p'.hom.hom.left := hp'.isClosedSubgroup
  have : IsClosedImmersion l'.hom.hom.left := hl'.isClosedSubgroup
  have hlp : IsClosedSubgroup (l ≫ p) := by
    change IsClosedImmersion (l.hom.hom.left ≫ p.hom.hom.left)
    infer_instance
  have hnq : IsClosedSubgroup (n ≫ q) := by
    change IsClosedImmersion (n.hom.hom.left ≫ q.hom.hom.left)
    infer_instance
  have hlplp : IsClosedSubgroup (l' ≫ p' ≫ l ≫ p) := by
    change IsClosedImmersion (l'.hom.hom.left ≫ p'.hom.hom.left ≫ l.hom.hom.left ≫
      p.hom.hom.left)
    infer_instance
  have : Mono (l ≫ p).hom.hom := hlp.mono_overHom
  have hle : SubgroupFunctor.range (n ≫ q) ≤ SubgroupFunctor.range (l ≫ p) := by
    rw [← hj]
    exact SubgroupFunctor.range_le_of_factor j rfl
  have hinf : SubgroupFunctor.range (l ≫ p) ⊓ SubgroupFunctor.range (n ≫ q) =
      SubgroupFunctor.range (n ≫ q) :=
    le_antisymm (fun _ _ hx => hx.2) (fun T _ hx => ⟨hle T hx, hx⟩)
  rw [hinf] at hM
  let e := hlplp.sourceIsoOfRangeEq hnq hM
  have he : e.hom ≫ n ≫ q = l' ≫ p' ≫ l ≫ p := hlplp.sourceIsoOfRangeEq_hom_comp hnq hM
  refine ⟨P', N', p', e.inv ≫ l', r', hp', hl'.iso_comp e.symm, hr', ?_, hP, hN, ?_⟩
  · have hD : (SubgroupFunctor.range (l ≫ p)).IsRepresentedBy (l ≫ p) := ⟨inferInstance, rfl⟩
    apply hD.hom_ext
    rw [Category.assoc, Category.assoc, ← he, Iso.inv_hom_id_assoc, hj]
  · intro X y
    have : IsIso (subgroupMultiplication l' r') := hmul'
    obtain ⟨w, rfl⟩ : ∃ w, w ≫ subgroupMultiplication l' r' = y :=
      ⟨y ≫ inv (subgroupMultiplication l' r'), by simp⟩
    refine ⟨w ≫ CartesianMonoidalCategory.fst _ _ ≫ e.hom.hom.hom,
      w ≫ CartesianMonoidalCategory.snd _ _, ?_⟩
    have hei : e.hom.hom.hom ≫ (e.inv ≫ l').hom.hom = l'.hom.hom := by
      rw [← Grp.comp_hom_hom, Iso.hom_inv_id_assoc]
    rw [comp_subgroupMultiplication_eq]
    simp only [Category.assoc, hei]

end Intersection

namespace LocalParabolic

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G L M : GroupScheme (Spec (CommRingCat.of F))}

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The Levi projections of two charts with the same Levi `M`, for groups `L` and `G`, agree
on rational characters of `M` along a homomorphism of their parabolics compatible with the
Levi embeddings. -/
theorem retract_comp_character_of_hom {B₁ : IntegralModel ↥𝒪[F] F L} {i₁ : M ⟶ L}
    {B : IntegralModel ↥𝒪[F] F G} {i : M ⟶ G} (C : LocalParabolic B₁ i₁)
    (D : LocalParabolic B i) (φ : C.P ⟶ D.P) (hφ : C.l ≫ φ = D.l)
    (χ : rationalCharacters M) :
    C.retract ≫ χ.toMul = (φ ≫ D.retract) ≫ χ.toMul := by
  obtain ⟨U, r, _, hr, hmul, _, _⟩ := C.levi.exists_unipotentRadical_retraction
  apply hom_eq_to_splitTorus_of_levi C.l r hr.1.isUnipotent hmul isSplitTorus_gm
  rw [← Category.assoc, C.retract_spec, Category.id_comp, ← Category.assoc,
    ← Category.assoc, hφ, D.retract_spec, Category.id_comp]

/-- **Heights through a closed embedding.** Let `C` be a chart of `L` and `D` a chart of `G`
with the same Levi `M`, and let `j : L ⟶ G` be a closed embedding compatible with the Levi
embeddings, mapping the parabolic of `C` into that of `D` and the integral points of `L` into
those of `G`. Then the height of `C` at `g` is the height of `D` at the image of `g`. -/
theorem height_eq_of_range_le [IsAffineHom G.X.hom] [IsAffineHom L.X.hom]
    {B₁ : IntegralModel ↥𝒪[F] F L} {i₁ : M ⟶ L}
    {B : IntegralModel ↥𝒪[F] F G} {i : M ⟶ G} (C : LocalParabolic B₁ i₁)
    (D : LocalParabolic B i) (j : L ⟶ G) [Mono j.hom.hom] (hj : i₁ ≫ j = i)
    (h : SubgroupFunctor.range (C.p ≫ j) ≤ SubgroupFunctor.range D.p)
    (hB : B₁.integralPoints ≤ B.integralPoints.comap (rationalPoints.map j))
    (g : rationalPoints L) :
    C.height g = D.height (rationalPoints.map j g) := by
  have : IsClosedImmersion C.p.hom.hom.left := C.parabolic.isClosedSubgroup
  have : IsClosedImmersion D.p.hom.hom.left := D.parabolic.isClosedSubgroup
  have : Mono C.p.hom.hom := Over.mono_of_mono_left _
  have : Mono D.p.hom.hom := Over.mono_of_mono_left _
  have : Mono (C.p ≫ j).hom.hom := by
    change Mono (C.p.hom.hom ≫ j.hom.hom)
    infer_instance
  obtain ⟨φ, hφp⟩ := SubgroupFunctor.exists_factor_of_range_le h
  have hφl : C.l ≫ φ = D.l := by
    have hD : (SubgroupFunctor.range D.p).IsRepresentedBy D.p := ⟨inferInstance, rfl⟩
    apply hD.hom_ext
    rw [Category.assoc, hφp, ← Category.assoc, C.inclusion, hj, D.inclusion]
  obtain ⟨_, ⟨b, rfl⟩, k, hk, hg⟩ := Set.eq_univ_iff_forall.mp C.covering g
  have hb : (rationalPoints.map C.p b)⁻¹ * g ∈ B₁.integralPoints := by
    rw [← hg, inv_mul_cancel_left]
    exact hk
  have hpb : rationalPoints.map D.p (rationalPoints.map φ b) =
      rationalPoints.map j (rationalPoints.map C.p b) := by
    have := congrArg (fun f => rationalPoints.map f b) hφp
    simpa only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc] using this
  have hrb : rationalPoints.map D.retract (rationalPoints.map φ b) =
      rationalPoints.map (φ ≫ D.retract) b := by
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  have hDb : (rationalPoints.map D.p (rationalPoints.map φ b))⁻¹ * rationalPoints.map j g ∈
      B.integralPoints := by
    rw [hpb, ← map_inv, ← map_mul]
    exact hB hb
  rw [C.height_eq g b hb, D.height_eq _ (rationalPoints.map φ b) hDb, hrb]
  unfold valuationHeight
  congr 2
  apply AddMonoidHom.ext
  intro χ
  rw [← rationalCharacterValuation_characterRestrict,
    ← rationalCharacterValuation_characterRestrict]
  congr 1
  exact congrArg Additive.ofMul (C.retract_comp_character_of_hom D φ hφl χ)

/-- Left translation by a point of the parabolic shifts the height by the valuation height of
its Levi component. -/
theorem height_map_mul [IsAffineHom G.X.hom] {B : IntegralModel ↥𝒪[F] F G} {i : M ⟶ G}
    (C : LocalParabolic B i) (y : rationalPoints C.P) (g : rationalPoints G) :
    C.height (rationalPoints.map C.p y * g) =
      valuationHeight M (rationalPoints.map C.retract y) + C.height g := by
  obtain ⟨_, ⟨a, rfl⟩, k, hk, rfl⟩ := Set.eq_univ_iff_forall.mp C.covering g
  rw [← mul_assoc, ← map_mul, C.height_eq _ (y * a)
    (by rw [inv_mul_cancel_left]; exact hk), C.height_eq _ a
    (by rw [inv_mul_cancel_left]; exact hk), map_mul, Facet.valuationHeight_mul]

end LocalParabolic

namespace Facet.Inherited.Parabolic

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v₀ : ToralPoint D ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P}

omit [FiniteDimensional ℝ V] in
/-- A rational Levi of a rational parabolic of the Levi of `J` is a rational Levi of a
rational parabolic of `G`. -/
theorem leviLifts (J : Y.Parabolic T q)
    {H L₁ : GroupScheme (Spec (CommRingCat.of F))} (q₁ : H ⟶ J.L.G) (i₁ : L₁ ⟶ H)
    (hq : IsParabolicSubgroup q₁) (hi : IsRationalLeviSubgroup i₁) :
    ∃ (Q : GroupScheme (Spec (CommRingCat.of F))) (q : Q ⟶ Y.C.G) (i : L₁ ⟶ Q),
      IsParabolicSubgroup q ∧ IsRationalLeviSubgroup i ∧ i ≫ q = i₁ ≫ q₁ ≫ J.l := by
  obtain ⟨U, r, hr, hmul⟩ := J.Q.levi.exists_unipotentRadical
  obtain ⟨V, s, hs, hmulQ⟩ := hi.exists_unipotentRadical
  obtain ⟨R, W, pR, nR, rR, hpR, hnR, -, -, he, -, -⟩ :=
    Langlands.Aubert.General.RepresentedParabolic.leviParabolicExtension F Y.C.G Y.C.redG
      J.Q.P J.L.G U J.Q.p J.Q.l r J.Q.parabolic J.Q.levi hr hmul H L₁ V q₁ i₁ s hq hi hs hmulQ
  refine ⟨R, pR, nR, hpR, hnR, ?_⟩
  rw [he, J.Q.inclusion]

omit [FiniteDimensional ℝ V] in
/-- Every chamber of `G` meets the Levi of `J` in a chamber of the slice that it contains, with the
same height on the Levi. -/
theorem exists_slice_chamber {s : Transport T k} {v : ToralPoint D ℚ} {d : ℚ}
    (J : Y.Parabolic T q) (L : J.Slice s v d) (a : Fin (Y.parabolics.n + 1))
    (g : rationalPoints J.L.G) :
    ∃ b, (L.parabolics.chart b).height g =
        (Y.parabolics.chart a).height (rationalPoints.map J.l g) ∧
      SubgroupFunctor.range ((L.parabolics.chart b).p ≫ J.l) ≤
        SubgroupFunctor.range (Y.parabolics.chart a).p := by
  let E := Y.parabolics.chart a
  have : IsAffineHom Y.C.G.X.hom := Y.C.redG.isAffineHom
  have : IsAffineHom J.L.G.X.hom := J.L.redG.isAffineHom
  have : Mono J.l.hom.hom := J.restricts.closed.mono_overHom
  obtain ⟨T', i', hi', c, hc⟩ := GroupScheme.ParabolicLeviTorus.exists_maximalSplitTorus_factor
    GroupScheme.parabolicDynamic Y.C.redG E.parabolic E.levi
  have hj : J.j ≫ J.Q.l ≫ J.Q.p = E.l ≫ E.p := by
    rw [J.Q.inclusion, J.inclusion, E.inclusion]
  obtain ⟨P', p', l', hp', hl', hlp, hP⟩ := exists_parabolic_inf_levi Y.C.redG J.Q.parabolic
    J.Q.levi E.parabolic E.levi J.j hj hi' c hc
  obtain ⟨b, hb⟩ := L.parabolics.complete P' p' l' hp' hl' hlp
  refine ⟨b, ?_⟩
  let C := L.parabolics.chart b
  have : Mono p'.hom.hom := hp'.isClosedSubgroup.mono_overHom
  have : Mono C.p.hom.hom := C.parabolic.isClosedSubgroup.mono_overHom
  obtain ⟨φ, hφ⟩ := SubgroupFunctor.exists_factor_of_range_le hb.le
  have hle : SubgroupFunctor.range (C.p ≫ J.l) ≤ SubgroupFunctor.range E.p := by
    have h₁ : SubgroupFunctor.range (C.p ≫ J.l) ≤ SubgroupFunctor.range (p' ≫ J.Q.l ≫ J.Q.p) :=
      SubgroupFunctor.range_le_of_factor φ (by rw [← Category.assoc, hφ, J.Q.inclusion])
    rw [hP] at h₁
    exact fun T x hx => (h₁ T hx).2
  exact ⟨C.height_eq_of_range_le E J.l J.inclusion hle J.compact.le g, hle⟩

omit [FiniteDimensional ℝ V] in
/-- Every chamber of the slice lifts to a chamber of `G` inside `Q` with the same height on the
Levi. -/
theorem exists_chamber_of_slice {s : Transport T k} {v : ToralPoint D ℚ} {d : ℚ}
    (J : Y.Parabolic T q) (L : J.Slice s v d) (b : Fin (L.parabolics.n + 1))
    (g : rationalPoints J.L.G) :
    ∃ a : J.Chambers, (Y.parabolics.chart a.val).height (rationalPoints.map J.l g) =
      (L.parabolics.chart b).height g := by
  let C := L.parabolics.chart b
  have : IsAffineHom Y.C.G.X.hom := Y.C.redG.isAffineHom
  have : IsAffineHom J.L.G.X.hom := J.L.redG.isAffineHom
  have : Mono J.l.hom.hom := J.restricts.closed.mono_overHom
  obtain ⟨U, r, hr, hmul⟩ := J.Q.levi.exists_unipotentRadical
  obtain ⟨V, u, hu, hmulC⟩ := C.levi.exists_unipotentRadical
  obtain ⟨R, W, pR, nR, rR, hpR, hnR, -, -, he, hRQ, hint⟩ :=
    Langlands.Aubert.General.RepresentedParabolic.leviParabolicExtension F Y.C.G Y.C.redG
      J.Q.P J.L.G U J.Q.p J.Q.l r J.Q.parabolic J.Q.levi hr hmul C.P Y.M.G V C.p C.l u
      C.parabolic C.levi hu hmulC
  have hY : nR ≫ pR = Y.i := by
    rw [he, J.Q.inclusion, ← Category.assoc, C.inclusion, J.inclusion]
  obtain ⟨a, ha⟩ := Y.parabolics.complete R pR nR hpR hnR hY
  refine ⟨⟨a, ha.le.trans hRQ⟩, ?_⟩
  have hle : SubgroupFunctor.range (C.p ≫ J.l) ≤
      SubgroupFunctor.range (Y.parabolics.chart a).p := by
    rw [← J.Q.inclusion, hint, ha]
    exact fun T x hx => hx.2
  exact (C.height_eq_of_range_le _ J.l J.inclusion hle J.compact.le g).symm

/-- The projected vertices of the chambers of `G` inside `Q` at a point of the Levi are the
projected vertices of the chambers of the slice. -/
theorem range_faceVertices_eq {s : Transport T k} {v : ToralPoint D ℚ} {d : ℚ}
    (J : Y.Parabolic T q) (L : J.Slice s v d) (g : rationalPoints J.L.G) :
    Set.range (J.faceVertices (rationalPoints.map J.l g)) =
      Set.range (L.parabolics.vertex (Y.M.project t e Y.height T) g) := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    obtain ⟨b, hb, -⟩ := J.exists_slice_chamber L a.val g
    exact ⟨b, by unfold faceVertices LocalParabolics.vertex; rw [hb]⟩
  · rintro _ ⟨b, rfl⟩
    obtain ⟨a, ha⟩ := J.exists_chamber_of_slice L b g
    exact ⟨a, by unfold faceVertices LocalParabolics.vertex; rw [ha]⟩

attribute [local instance] faceLeviRelativeMeas faceLeviRelativeBorel

/-- **The face weight on the Levi.** At a point of the Levi of `J`, the face weight of `J` is the
Arthur weight of the projected vertices of the chambers of the slice. -/
theorem faceWeight_map_levi {s : Transport T k} {v : ToralPoint D ℚ} {d : ℚ}
    (J : Y.Parabolic T q) (L : J.Slice s v d) (g : rationalPoints J.L.G) :
    J.faceWeight (rationalPoints.map J.l g) =
      arthurWeight volume (L.parabolics.vertex (Y.M.project t e Y.height T) g) := by
  rw [faceWeight_eq_hull]
  unfold arthurWeight
  rw [range_faceVertices_eq J L g]

end Facet.Inherited.Parabolic

end Langlands.Endoscopy.Weighted
