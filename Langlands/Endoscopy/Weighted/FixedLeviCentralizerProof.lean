import Langlands.Endoscopy.Weighted.FixedLeviCentralizer
import Langlands.GroupScheme.RelativeLevi.ParabolicBaseChange
import Langlands.GroupScheme.RelativeLevi.DynamicProof
import Langlands.GroupScheme.RelativeLevi.ConjugacyProof
import Langlands.GroupScheme.Rational.ParabolicLeviRealization
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.AbelianScheme.Tate.BaseChangeCoherence
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.GroupScheme.Rational.CocharacterMaximalSplitTorusProof
import Langlands.GroupScheme.Reductive.SplitIsogenyRigidityReduction
import Langlands.GroupScheme.IdentityComponent
import Langlands.GroupScheme.FieldOpenSubgroup
import Langlands.GroupScheme.Dynamic.BaseConnectedProof
import Langlands.GroupScheme.RelativeLevi.OppositeBorelLocalConstruction
import Langlands.GroupScheme.Rational.RelativeRootSignInclusionsProof
import Langlands.GroupScheme.Rational.SplitTorusFactorization

/-! # Proof that the connected fixed group of a stable Levi is a split-torus centralizer -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.FixedLeviCentralizerProof

open Langlands.GroupScheme

section Cocharacters

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  {T : CommGroupScheme (Spec (CommRingCat.of k))}

/-- If finitely many cocharacters of a maximal split torus of a connected reductive group all
have the same dynamic parabolic, then the dynamic centralizer of their sum lies in the dynamic
centralizer of each of them. -/
theorem centralizer_sum_le (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G)
    (hi : IsMaximalSplitTorus i) {J : Type*} (s : Finset J) (ν : J → cocharacterLattice T)
    {a : J} (ha : a ∈ s)
    (hP : ∀ b ∈ s, Dynamic.parabolic (CommGroupScheme.groupHom (ν b) ≫ i) =
      Dynamic.parabolic (CommGroupScheme.groupHom (ν a) ≫ i)) :
    Dynamic.centralizer (CommGroupScheme.groupHom (∑ b ∈ s, ν b) ≫ i) ≤
      Dynamic.centralizer (CommGroupScheme.groupHom (ν a) ≫ i) := by
  have := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hsign := fun z w => (relativeRootSignInclusions k G hG T i hi z w).1
  -- every root has the same sign condition on all the cocharacters
  have hsame : ∀ b ∈ s, ∀ α ∈ relativeRoots i,
      (0 ≤ latticePairing T α (ν b) ↔ 0 ≤ latticePairing T α (ν a)) := by
    intro b hb α hα
    exact ⟨(hsign (ν b) (ν a)).1 (hP b hb).le α hα,
      (hsign (ν a) (ν b)).1 (hP b hb).ge α hα⟩
  rw [← Dynamic.parabolic_inf_opposite_eq_centralizer,
    ← Dynamic.parabolic_inf_opposite_eq_centralizer,
    ← groupHom_neg_comp_eq_oppositeCocharacter, ← groupHom_neg_comp_eq_oppositeCocharacter]
  have h1 : Dynamic.parabolic (CommGroupScheme.groupHom (∑ b ∈ s, ν b) ≫ i) ≤
      Dynamic.parabolic (CommGroupScheme.groupHom (ν a) ≫ i) := by
    refine (hsign _ _).2 fun α hα hsum => ?_
    by_contra hneg
    have hlt : ∀ b ∈ s, latticePairing T α (ν b) < 0 := fun b hb =>
      lt_of_not_ge fun h => hneg ((hsame b hb α hα).1 h)
    have hs : s.Nonempty := ⟨a, ha⟩
    rw [map_sum] at hsum
    exact absurd hsum (not_le.mpr (Finset.sum_neg hlt hs))
  have h2 : Dynamic.parabolic (CommGroupScheme.groupHom (-∑ b ∈ s, ν b) ≫ i) ≤
      Dynamic.parabolic (CommGroupScheme.groupHom (-ν a) ≫ i) := by
    refine (hsign _ _).2 fun α hα hsum => ?_
    rw [map_neg, Left.nonneg_neg_iff] at hsum ⊢
    by_contra hpos
    rw [not_le] at hpos
    have hnn : ∀ b ∈ s, 0 ≤ latticePairing T α (ν b) := fun b hb =>
      (hsame b hb α hα).2 hpos.le
    rw [map_sum] at hsum
    have := Finset.single_le_sum hnn ha
    omega
  exact fun U g hg => ⟨h1 U hg.1, h2 U hg.2⟩

/-- A cocharacter of a subgroup `M` whose ambient dynamic centralizer contains `M` is central
in `M`. -/
theorem isCentral_of_range_le_centralizer {S : Scheme.{u}} {G M : GroupScheme S} (j : M ⟶ G)
    [Mono j.hom.hom] (ψ : (Gm S).toGrp ⟶ M)
    (h : SubgroupFunctor.range j ≤ Dynamic.centralizer (ψ ≫ j)) : IsCentral ψ := by
  intro T x T' a y
  have hmem : y ≫ j.hom.hom ∈ (Dynamic.centralizer (ψ ≫ j)).carrier T' :=
    h T' (SubgroupFunctor.mem_range.2 ⟨y, rfl⟩)
  have hc := (Dynamic.commute_cocharacter_of_mem_centralizer (ψ ≫ j) hmem (a ≫ x)).eq
  change (a ≫ x ≫ ψ.hom.hom) * y = y * (a ≫ x ≫ ψ.hom.hom)
  apply (cancel_mono j.hom.hom).1
  rw [MonObj.mul_comp, MonObj.mul_comp]
  simp only [Grp.comp_hom_hom, Category.assoc] at hc ⊢
  exact hc.symm

/-- A central cocharacter of a closed subgroup `M` factors through every torus of `M` that is a
maximal split torus of the ambient group. -/
theorem exists_cocharacter_of_isCentral {k : Type u} [Field k]
    {G M : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom M.X.hom] {j : M ⟶ G}
    (hj : IsClosedSubgroup j) {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {s : S.toGrp ⟶ M} (hs : IsMaximalSplitTorus (s ≫ j))
    (ψ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ M) (hψ : IsCentral ψ) :
    ∃ ν : cocharacterLattice S, CommGroupScheme.groupHom ν ≫ s = ψ := by
  obtain ⟨D, π, i', hi', hπ, hc⟩ :=
    IsSplitTorus.exists_factor_isSplitSubtorus' isSplitTorus_gm ψ
  obtain ⟨g, hg⟩ := IsCentralSplitTorus.exists_factor_of_isMaximalSplitTorus hj hs
    (a := i') ⟨hi', hc hψ⟩
  exact ⟨Additive.ofMul (π ≫ g), by
    change (π ≫ g) ≫ s = ψ
    rw [Category.assoc, hg, hπ]⟩

end Cocharacters


/-- Over a field, a relative parabolic subgroup of a connected reductive group is a parabolic
subgroup. -/
theorem isParabolicSubgroup_of_relative {k : Type u} [Field k]
    {G P : GroupScheme (Spec (CommRingCat.of k))} (hG : IsConnectedReductive G)
    {p : P ⟶ G} (hp : IsRelativeParabolicSubgroup p) : IsParabolicSubgroup p := by
  have h := hp.isParabolicSubgroup_baseChange hG.isReductive (𝟙 _)
  have e : (baseChangeIdIso P).symm.hom ≫ (GroupScheme.baseChange (𝟙 _)).map p ≫
      (baseChangeIdIso G).hom = p := by
    rw [Iso.symm_hom, Iso.inv_comp_eq]
    exact ((Functor.mapGrpNatIso Over.pullbackId) ≪≫ Functor.mapGrpIdIso).hom.naturality p
  rw [← e, ← Category.assoc]
  exact (h.iso_comp _).comp_iso _

/-- Composition preserves equality of ranges. -/
theorem range_comp_congr {S : Scheme.{u}} {A A' B C : GroupScheme S} {f : A ⟶ B} {f' : A' ⟶ B}
    (h : SubgroupFunctor.range f = SubgroupFunctor.range f') (g : B ⟶ C) :
    SubgroupFunctor.range (f ≫ g) = SubgroupFunctor.range (f' ≫ g) := by
  have key : ∀ {A A' : GroupScheme S} {f : A ⟶ B} {f' : A' ⟶ B},
      SubgroupFunctor.range f ≤ SubgroupFunctor.range f' →
        SubgroupFunctor.range (f ≫ g) ≤ SubgroupFunctor.range (f' ≫ g) := by
    intro A A' f f' h T x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.1 hx
    obtain ⟨y', hy'⟩ := SubgroupFunctor.mem_range.1 (h T (SubgroupFunctor.mem_range.2 ⟨y, rfl⟩))
    exact SubgroupFunctor.mem_range.2 ⟨y', by
      rw [Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc, hy', Category.assoc]⟩
  exact le_antisymm (key h.le) (key h.ge)

/-- Over a field, a relative parabolic subgroup and a relative Levi subgroup of it are the
dynamic parabolic and the dynamic centralizer of a single cocharacter. -/
theorem exists_cocharacter_of_relative {k : Type u} [Field k]
    {G P L : GroupScheme (Spec (CommRingCat.of k))} (hG : IsConnectedReductive G)
    {p : P ⟶ G} (hp : IsRelativeParabolicSubgroup p) {l : L ⟶ P}
    (hl : IsRelativeLeviSubgroup l) :
    ∃ ψ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G,
      SubgroupFunctor.range p = Dynamic.parabolic ψ ∧
        SubgroupFunctor.range (l ≫ p) = Dynamic.centralizer ψ := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hpar := isParabolicSubgroup_of_relative hG hp
  have hpc : IsClosedSubgroup p := hpar.isClosedSubgroup
  obtain ⟨χ, hχ⟩ := (parabolicDynamic k G hG P p hpc).1 hpar
  have hpP : (Dynamic.parabolic χ).IsRepresentedBy p := ⟨hp.mono, hχ⟩
  have hZ := Dynamic.Affine.isRepresentedBy_centralizerHom χ
  have hU := Dynamic.Affine.isRepresentedBy_unipotentHom χ
  have hZP : SubgroupFunctor.range (Dynamic.Affine.centralizerHom χ) ≤ Dynamic.parabolic χ := by
    rw [hZ.2]; exact Dynamic.centralizer_le_parabolic χ
  have hUP : SubgroupFunctor.range (Dynamic.Affine.unipotentHom χ) ≤ Dynamic.parabolic χ := by
    rw [hU.2]; exact Dynamic.unipotent_le_parabolic χ
  set z := hpP.liftOfLE _ hZP with hzdef
  set r := hpP.liftOfLE _ hUP with hrdef
  have hzp : z ≫ p = Dynamic.Affine.centralizerHom χ := hpP.liftOfLE_comp _ hZP
  have hrp : r ≫ p = Dynamic.Affine.unipotentHom χ := hpP.liftOfLE_comp _ hUP
  obtain ⟨-, hrad, hlevi⟩ := dynamicRelativeLevi _ G P _ _ χ p _ _ hG.isReductive hpP hU hZ
  obtain ⟨v, hv, -⟩ := relativeLeviConjugacy _ G P _ _ L p r z l hG.isReductive hp
    (hrad r hrp) (hlevi z hzp) hl
  set w := (v ≫ r.hom.hom) ≫ p.hom.hom with hwdef
  have hw : w ∈ (Dynamic.unipotent χ).carrier (Over.mk (𝟙 _)) := by
    rw [← hU.2]
    exact SubgroupFunctor.mem_range.2 ⟨v, by rw [hwdef, Category.assoc, ← Grp.comp_hom_hom, hrp]⟩
  refine ⟨χ ≫ (G.innerIso w).hom, ?_, ?_⟩
  · rw [DynamicLeviConjugacy.parabolic_comp_innerIso_eq χ (Dynamic.unipotent_le_parabolic χ _ hw),
      hχ]
  · refine DynamicLeviConjugacy.range_eq_of_range_comp_inv_eq (l ≫ p) (G.innerIso w) _ ?_
    rw [← Dynamic.centralizer_eq_comap_of_iso, ← hZ.2, ← hzp, Category.assoc,
      range_comp_congr hv, Category.assoc, ← Category.assoc _ p, innerIso_hom_comp,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Points of a commutative group map to commuting points. -/
theorem commute_comp {S : Scheme.{u}} {T : CommGroupScheme S} {G : GroupScheme S}
    (t : T.toGrp ⟶ G) {U : Over S} (x y : U ⟶ T.X) :
    Commute (x ≫ t.hom.hom) (y ≫ t.hom.hom) := by
  change (x ≫ t.hom.hom) * (y ≫ t.hom.hom) = (y ≫ t.hom.hom) * (x ≫ t.hom.hom)
  rw [← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm]

/-- A cocharacter lies in its own dynamic centralizer. -/
theorem range_le_centralizer {S : Scheme.{u}} {G : GroupScheme S}
    (χ : (Gm S).toGrp ⟶ G) : SubgroupFunctor.range χ ≤ Dynamic.centralizer χ := by
  rw [← torusCentralizer_gm_eq_dynamicCentralizer]
  intro U x hx V b s
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.1 hx
  rw [← Category.assoc]
  exact commute_comp χ _ _

/-- A subgroup functor stable under an automorphism is stable under its inverse. -/
theorem comap_inv_range {S : Scheme.{u}} {H G : GroupScheme S} {j : H ⟶ G} (e : G ≅ G)
    (eH : H ≅ H) (h : j ≫ e.hom = eH.hom ≫ j) :
    (SubgroupFunctor.range j).comap e.inv = SubgroupFunctor.range j := by
  have h' : j ≫ e.inv = eH.inv ≫ j := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  refine SubgroupFunctor.ext fun T => Subgroup.ext fun x => ?_
  rw [SubgroupFunctor.mem_comap, SubgroupFunctor.mem_range, SubgroupFunctor.mem_range]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y ≫ eH.hom.hom.hom, ?_⟩
    have := congrArg (fun z => z ≫ e.hom.hom.hom) hy
    simp only [Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id, Grp.id_hom_hom,
      Category.comp_id] at this
    rw [← this, Category.assoc, ← Grp.comp_hom_hom, h]
  · rintro ⟨y, rfl⟩
    exact ⟨y ≫ eH.inv.hom.hom, by
      rw [Category.assoc, ← Grp.comp_hom_hom, ← h', Grp.comp_hom_hom, Category.assoc]⟩

/-- The dynamic parabolic of a cocharacter followed by an automorphism. -/
theorem parabolic_comp_hom {S : Scheme.{u}} {G : GroupScheme S} (χ : (Gm S).toGrp ⟶ G)
    (e : G ≅ G) : Dynamic.parabolic (χ ≫ e.hom) = (Dynamic.parabolic χ).comap e.inv := by
  have := Dynamic.parabolic_eq_comap_of_iso (χ ≫ e.hom) e.symm
  rwa [Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id] at this

/-- The dynamic centralizer of a cocharacter followed by an automorphism. -/
theorem centralizer_comp_hom {S : Scheme.{u}} {G : GroupScheme S} (χ : (Gm S).toGrp ⟶ G)
    (e : G ≅ G) : Dynamic.centralizer (χ ≫ e.hom) = (Dynamic.centralizer χ).comap e.inv := by
  have := Dynamic.centralizer_eq_comap_of_iso (χ ≫ e.hom) e.symm
  rwa [Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id] at this

/-- A subgroup functor centralizing finitely many cocharacters of a commutative group
centralizes their sum. -/
theorem le_centralizer_sum {S : Scheme.{u}} {T : CommGroupScheme S} {G : GroupScheme S}
    (t : T.toGrp ⟶ G) (F : SubgroupFunctor G) {J : Type*} [DecidableEq J] (s : Finset J)
    (M : J → cocharacterLattice T)
    (h : ∀ r ∈ s, F ≤ Dynamic.centralizer (CommGroupScheme.groupHom (M r) ≫ t)) :
    F ≤ Dynamic.centralizer (CommGroupScheme.groupHom (∑ r ∈ s, M r) ≫ t) := by
  induction s using Finset.induction_on with
  | empty =>
    intro U x _
    rw [← torusCentralizer_gm_eq_dynamicCentralizer]
    intro V b s'
    rw [Finset.sum_empty, Grp.comp_hom_hom, ← Category.assoc, comp_groupHom_zero,
      MonObj.one_comp]
    exact Commute.one_right _
  | @insert a s ha ih =>
    intro U x hx
    have h1 := h a (Finset.mem_insert_self a s) U hx
    have h2 := ih (fun r hr => h r (Finset.mem_insert_of_mem hr)) U hx
    rw [← torusCentralizer_gm_eq_dynamicCentralizer] at h1 h2 ⊢
    intro V b s'
    have e1 := h1 V b s'
    have e2 := h2 V b s'
    rw [Grp.comp_hom_hom, ← Category.assoc] at e1 e2
    rw [Finset.sum_insert ha, Grp.comp_hom_hom, ← Category.assoc, comp_groupHom_add,
      MonObj.mul_comp]
    exact e1.mul_right e2

/-- If each cocharacter of a family, moved by `e`, is the next one, then the sum of the first
`m` cocharacters moved by `e` is the sum of the shifted family. -/
theorem sum_comp_shift {S : Scheme.{u}} {T : CommGroupScheme S} {G : GroupScheme S}
    (t : T.toGrp ⟶ G) (e : G ⟶ G) (M : ℕ → cocharacterLattice T)
    (h : ∀ r, CommGroupScheme.groupHom (M r) ≫ t ≫ e =
      CommGroupScheme.groupHom (M (r + 1)) ≫ t) (m : ℕ) :
    CommGroupScheme.groupHom (∑ r ∈ Finset.range m, M r) ≫ t ≫ e =
      CommGroupScheme.groupHom (∑ r ∈ Finset.range m, M (r + 1)) ≫ t := by
  induction m with
  | zero =>
    apply hom_ext_points
    intro U x
    simp only [Finset.range_zero, Finset.sum_empty, Grp.comp_hom_hom, ← Category.assoc,
      comp_groupHom_zero, MonObj.one_comp]
  | succ m ih =>
    apply hom_ext_points
    intro U x
    have h1 := congrArg (fun f => x ≫ f.hom.hom) ih
    have h2 := congrArg (fun f => x ≫ f.hom.hom) (h m)
    simp only [Grp.comp_hom_hom, ← Category.assoc] at h1 h2 ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ, comp_groupHom_add, comp_groupHom_add,
      MonObj.mul_comp, MonObj.mul_comp, MonObj.mul_comp, h1, h2]

/-- **An invariant cocharacter with the Levi as centralizer.** If an automorphism `α` of finite
order of a connected reductive group preserves a relative parabolic subgroup and a relative
Levi subgroup of it, then some `α`-invariant cocharacter has the Levi as dynamic centralizer. -/
theorem exists_fixed_cocharacter {k : Type u} [Field k]
    {G P L : GroupScheme (Spec (CommRingCat.of k))} (hG : IsConnectedReductive G)
    (α : Aut G) (n : ℕ) (hn : 0 < n) (hαn : α ^ n = 1)
    {p : P ⟶ G} {l : L ⟶ P} (hp : IsRelativeParabolicSubgroup p)
    (hl : IsRelativeLeviSubgroup l) (αP : P ≅ P) (αL : Aut L)
    (hαP : p ≫ α.asIso.hom = αP.hom ≫ p) (hαL : l ≫ αP.hom = αL.asIso.hom ≫ l) :
    ∃ χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G, χ ≫ α.asIso.hom = χ ∧
      Dynamic.centralizer χ = SubgroupFunctor.range (l ≫ p) := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  obtain ⟨ψ, hψP, hψZ⟩ := exists_cocharacter_of_relative hG hp hl
  have hpc : IsClosedSubgroup p := (isParabolicSubgroup_of_relative hG hp).isClosedSubgroup
  have hlpc : IsClosedSubgroup (l ≫ p) := hl.isClosedSubgroup.comp hpc
  have : IsClosedImmersion (l ≫ p).hom.hom.left := hlpc
  have hlpm : Mono (l ≫ p).hom.hom := Over.mono_of_mono_left _
  have : IsAffineHom P.X.hom := hp.isAffineHom
  have : IsClosedImmersion l.hom.hom.left := hl.isClosedSubgroup
  have : IsAffineHom L.X.hom := by
    rw [← Over.w l.hom.hom]
    infer_instance
  -- stability of the parabolic and the Levi
  have hPst : (SubgroupFunctor.range p).comap α.asIso.inv = SubgroupFunctor.range p :=
    comap_inv_range α.asIso αP hαP
  have hLst : (SubgroupFunctor.range (l ≫ p)).comap α.asIso.inv =
      SubgroupFunctor.range (l ≫ p) := by
    refine comap_inv_range α.asIso αL.asIso ?_
    rw [Category.assoc, hαP, ← Category.assoc, hαL, Category.assoc]
  -- the orbit of `ψ`
  set ν : ℕ → ((Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) := fun r => ψ ≫ (α ^ r).asIso.hom
    with hνdef
  have hνsucc : ∀ r, ν (r + 1) = ν r ≫ α.asIso.hom := fun r => by
    simp only [hνdef, pow_succ', Aut.mul_asIso, Iso.trans_hom, Category.assoc]
  have hν0 : ν 0 = ψ := by
    simp only [hνdef, pow_zero, Aut.one_asIso, Iso.refl_hom, Category.comp_id]
  have hνmod : ∀ r, ν (r % n) = ν r := fun r => by
    simp only [hνdef, ← pow_eq_pow_mod r hαn]
  have hνP : ∀ r, Dynamic.parabolic (ν r) = SubgroupFunctor.range p := by
    intro r
    induction r with
    | zero => rw [hν0, hψP]
    | succ r ih => rw [hνsucc, parabolic_comp_hom, ih, hPst]
  have hνZ : ∀ r, Dynamic.centralizer (ν r) = SubgroupFunctor.range (l ≫ p) := by
    intro r
    induction r with
    | zero => rw [hν0, hψZ]
    | succ r ih => rw [hνsucc, centralizer_comp_hom, ih, hLst]
  -- a maximal split torus through `ψ`, inside the Levi
  obtain ⟨T, t, c0, ht, hc0⟩ := cocharacterMaximalSplitTorus k G ψ
  have hLrep : (Dynamic.centralizer ψ).IsRepresentedBy (l ≫ p) := ⟨hlpm, hψZ⟩
  have htZ : SubgroupFunctor.range t ≤ Dynamic.centralizer ψ := by
    rw [← torusCentralizer_gm_eq_dynamicCentralizer, ← hc0]
    intro U x hx V b s
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.1 hx
    rw [Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc]
    exact commute_comp t _ _
  set s := hLrep.liftOfLE t htZ with hsdef
  have hs : s ≫ l ≫ p = t := hLrep.liftOfLE_comp t htZ
  have hsmax : IsMaximalSplitTorus (s ≫ (l ≫ p)) := by rw [hs]; exact ht
  -- every `ν r` is a cocharacter of the torus
  have hcc : ∀ r, ∃ cc : cocharacterLattice T, CommGroupScheme.groupHom cc ≫ t = ν r := by
    intro r
    have hle : SubgroupFunctor.range (ν r) ≤ Dynamic.centralizer ψ := by
      rw [← hψZ, ← hνZ r]; exact range_le_centralizer _
    have hfac := hLrep.liftOfLE_comp (ν r) hle
    have hcent : IsCentral (hLrep.liftOfLE (ν r) hle) := by
      refine isCentral_of_range_le_centralizer (l ≫ p) _ ?_
      rw [hfac, hνZ r]
    obtain ⟨cc, hcc⟩ := exists_cocharacter_of_isCentral hlpc hsmax _ hcent
    exact ⟨cc, by rw [← hs, ← Category.assoc, hcc, hfac]⟩
  choose cc hcc using hcc
  set M : ℕ → cocharacterLattice T := fun r => cc (r % n) with hMdef
  have hM : ∀ r, CommGroupScheme.groupHom (M r) ≫ t = ν r := fun r => by
    rw [hMdef]; dsimp only; rw [hcc, hνmod]
  refine ⟨CommGroupScheme.groupHom (∑ r ∈ Finset.range n, M r) ≫ t, ?_, ?_⟩
  · -- invariance
    have hstep : ∀ r, CommGroupScheme.groupHom (M r) ≫ t ≫ α.asIso.hom =
        CommGroupScheme.groupHom (M (r + 1)) ≫ t := fun r => by
      rw [← Category.assoc, hM, hM, hνsucc]
    have hsum : ∑ r ∈ Finset.range n, M (r + 1) = ∑ r ∈ Finset.range n, M r := by
      have h1 := Finset.sum_range_succ M n
      have h2 := Finset.sum_range_succ' M n
      have hMn : M n = M 0 := by simp only [hMdef, Nat.mod_self, Nat.zero_mod]
      rw [h1, hMn] at h2
      exact (add_right_cancel h2).symm
    rw [Category.assoc, sum_comp_shift t α.asIso.hom M hstep n, hsum]
  · apply le_antisymm
    · have h0 : 0 ∈ Finset.range n := Finset.mem_range.2 hn
      refine (centralizer_sum_le hG t ht (Finset.range n) M h0
        fun b _ => ?_).trans ?_
      · rw [hM, hM, hνP, hνP]
      · rw [hM, hνZ]
    · exact le_centralizer_sum t _ _ M fun r _ => by rw [hM, hνZ]

/-- Homomorphisms of group schemes map commuting points to commuting points. -/
theorem commute_comp_hom {S : Scheme.{u}} {H G : GroupScheme S} (f : H ⟶ G) {U : Over S}
    {x y : U ⟶ H.X} (h : Commute x y) : Commute (x ≫ f.hom.hom) (y ≫ f.hom.hom) := by
  change (x ≫ f.hom.hom) * (y ≫ f.hom.hom) = (y ≫ f.hom.hom) * (x ≫ f.hom.hom)
  rw [← MonObj.mul_comp, ← MonObj.mul_comp, h.eq]

/-- Cancellation of a homomorphism that is a monomorphism of schemes. -/
theorem cancel_mono_hom {S : Scheme.{u}} {H G K : GroupScheme S} (m : G ⟶ K) [Mono m.hom.hom]
    {f g : H ⟶ G} (h : f ≫ m = g ≫ m) : f = g := by
  apply hom_ext_points
  intro T x
  apply (cancel_mono m.hom.hom).1
  have := congrArg (fun φ : H ⟶ K => x ≫ φ.hom.hom) h
  simpa only [Grp.comp_hom_hom, Category.assoc] using this

/-- A point whose image under a monomorphism centralizes the image of a cocharacter
centralizes the cocharacter. -/
theorem mem_centralizer_of_comp {S : Scheme.{u}} {D G : GroupScheme S} (i : D ⟶ G)
    [Mono i.hom.hom] (χ : (Gm S).toGrp ⟶ D) {T : Over S} {g : T ⟶ D.X}
    (h : g ≫ i.hom.hom ∈ (Dynamic.centralizer (χ ≫ i)).carrier T) :
    g ∈ (Dynamic.centralizer χ).carrier T := by
  rw [← torusCentralizer_gm_eq_dynamicCentralizer] at h ⊢
  intro V b s
  have h' := h V b s
  simp only [Grp.comp_hom_hom, ← Category.assoc] at h'
  change (b ≫ g) * (s ≫ χ.hom.hom) = (s ≫ χ.hom.hom) * (b ≫ g)
  apply (cancel_mono i.hom.hom).1
  rw [MonObj.mul_comp, MonObj.mul_comp]
  exact h'.eq

/-- Over a field, a homomorphism from a connected group scheme factors through every open
subgroup given by an open immersion. -/
theorem exists_lift_of_isOpenImmersion {k : Type u} [Field k]
    {K C D : GroupScheme (Spec (CommRingCat.of k))} [ConnectedSpace K.X.left]
    (j : D ⟶ C) [IsOpenImmersion j.hom.hom.left] (g : K ⟶ C) :
    ∃ g' : K ⟶ D, g' ≫ j = g := by
  have hcl : IsClosed (Set.range j.hom.hom.left) := FieldOpenSubgroup.isClosed_range j.hom.hom
  have hop : IsOpen (Set.range j.hom.hom.left) := j.hom.hom.left.isOpenEmbedding.isOpen_range
  have h1 : Set.range g.hom.hom.left ⊆ IdentityComponent.identitySet C :=
    IdentityComponent.range_subset_identitySet C g.hom.hom η[K.X] (IsMonHom.one_hom _)
  have h2 : IdentityComponent.identitySet C ⊆ Set.range j.hom.hom.left := by
    apply IsClopen.connectedComponent_subset ⟨hcl, hop⟩
    refine ⟨η[D.X].left (IdentityComponent.basePoint k), ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, IsMonHom.one_hom]
    rfl
  exact ⟨IdentityComponent.liftHom j g (h1.trans h2), IdentityComponent.liftHom_fac _ _ _⟩

/-- The inclusion of the neutral fixed group is fixed by the automorphism. -/
theorem comp_hom_eq_of_isConnectedFixed {k : Type u} [Field k]
    {G D : GroupScheme (Spec (CommRingCat.of k))} {α : Aut G} {i : D ⟶ G}
    (hi : IsConnectedFixed α i) : i ≫ α.asIso.hom = i := by
  obtain ⟨-, C, fC, j, hrep, -, hji⟩ := hi
  have hfix : fC ≫ α.asIso.hom = fC := by
    apply hom_ext_points
    intro T x
    have hx : x ≫ fC.hom.hom ∈ (endomorphismFixedSubgroup α.asIso.hom).carrier T := by
      rw [← hrep.2]; exact SubgroupFunctor.mem_range.2 ⟨x, rfl⟩
    rw [Grp.comp_hom_hom, ← Category.assoc]
    exact hx
  rw [← hji, Category.assoc, hfix]

/-- A homomorphism with connected source into `G` that is fixed by `α` factors through the
neutral fixed group. -/
theorem exists_lift_of_isConnectedFixed {k : Type u} [Field k]
    {G K D : GroupScheme (Spec (CommRingCat.of k))} [ConnectedSpace K.X.left]
    {α : Aut G} {i : D ⟶ G} (hi : IsConnectedFixed α i) (g : K ⟶ G)
    (hg : g ≫ α.asIso.hom = g) : ∃ g' : K ⟶ D, g' ≫ i = g := by
  obtain ⟨-, C, fC, j, hrep, hj, hji⟩ := hi
  have : IsOpenImmersion j.hom.hom.left := hj
  have hle : SubgroupFunctor.range g ≤ endomorphismFixedSubgroup α.asIso.hom := by
    intro T x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.1 hx
    change (y ≫ g.hom.hom) ≫ α.asIso.hom.hom.hom = y ≫ g.hom.hom
    rw [Category.assoc, ← Grp.comp_hom_hom, hg]
  obtain ⟨g', hg'⟩ := exists_lift_of_isOpenImmersion j (hrep.liftOfLE g hle)
  exact ⟨g', by rw [← hji, ← Category.assoc, hg', hrep.liftOfLE_comp]⟩

end Langlands.Endoscopy.Weighted.FixedLeviCentralizerProof

namespace Langlands.Endoscopy.Weighted

open Langlands.GroupScheme FixedLeviCentralizerProof

/-- **The neutral fixed group of a stable Levi is a split-torus centralizer** (Waldspurger 2009,
§4.3, p. 142). -/
theorem fixedLeviCentralizer : FixedLeviCentralizerStatement.{u} := by
  intro k _ G hG α n hn _ hαn P L p l hp hl αP αL hαP hαL D DL i iL hi hiL f hf
  obtain ⟨χ, hχα, hχZ⟩ := exists_fixed_cocharacter hG α n hn hαn hp hl αP αL hαP hαL
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  have hpc : IsClosedSubgroup p := (isParabolicSubgroup_of_relative hG hp).isClosedSubgroup
  have hlpc : IsClosedSubgroup (l ≫ p) := hl.isClosedSubgroup.comp hpc
  have : IsClosedImmersion (l ≫ p).hom.hom.left := hlpc
  have hlpm : Mono (l ≫ p).hom.hom := Over.mono_of_mono_left _
  -- the neutral fixed group `D` is a closed subgroup
  obtain ⟨hDc, C, fC, j, hrep, hj, hji⟩ := id hi
  have : ConnectedSpace D.X.left := hDc
  have : IsOpenImmersion j.hom.hom.left := hj
  have hCc : IsClosedSubgroup fC := hrep.isClosedSubgroup_of_isClosedRepresentable
    (endomorphismFixedSubgroup_isClosedRepresentable _)
  have : IsClosedImmersion fC.hom.hom.left := hCc
  have : IsClosedImmersion j.hom.hom.left :=
    IsClosedImmersion.of_isPreimmersion _ (FieldOpenSubgroup.isClosed_range j.hom.hom)
  have : IsClosedImmersion i.hom.hom.left := by
    rw [← hji]
    change IsClosedImmersion (j.hom.hom.left ≫ fC.hom.hom.left)
    infer_instance
  have : Mono i.hom.hom := Over.mono_of_mono_left _
  have : IsAffineHom D.X.hom := by rw [← Over.w i.hom.hom]; infer_instance
  have : LocallyOfFiniteType D.X.hom := by rw [← Over.w i.hom.hom]; infer_instance
  have : IsAffine D.X.left := isAffine_of_isAffineHom D.X.hom
  -- the invariant cocharacter lands in `D`
  have : ConnectedSpace (Gm (Spec (CommRingCat.of k))).toGrp.X.left :=
    isSplitTorus_gm.connectedSpace
  obtain ⟨χD, hχD⟩ := exists_lift_of_isConnectedFixed hi χ hχα
  -- its dynamic centralizer `H` in `D`
  have hHrep := Dynamic.Affine.isRepresentedBy_centralizerHom χD
  have hHc := Dynamic.Affine.isClosedSubgroup_centralizerHom χD
  have : Mono (Dynamic.Affine.centralizerHom χD).hom.hom := hHrep.1
  have : IsClosedImmersion (Dynamic.Affine.centralizerHom χD).hom.hom.left := hHc
  have : IsAffineHom (Dynamic.Affine.centralizerScheme χD).X.hom := by
    rw [← Over.w (Dynamic.Affine.centralizerHom χD).hom.hom]; infer_instance
  have : ConnectedSpace (Dynamic.Affine.centralizerScheme χD).X.left :=
    DynamicBaseConnected.connectedSpace_centralizer D χD hHrep
  set hH := Dynamic.Affine.centralizerHom χD with hHdef
  -- the split torus: the image of `χD` in `H`, which is central there
  have hle := range_le_centralizer χD
  set χH := hHrep.liftOfLE χD hle with hχHdef
  have hχH : χH ≫ hH = χD := hHrep.liftOfLE_comp χD hle
  have hχHc : IsCentral χH := by
    refine isCentral_of_range_le_centralizer hH χH ?_
    rw [hχH, hHrep.2]
  obtain ⟨A, π, aH, haH, hπ, hcen⟩ := IsSplitTorus.exists_factor_isSplitSubtorus' isSplitTorus_gm χH
  have haHc := hcen hχHc
  refine ⟨A, aH ≫ hH, ⟨haH.1, haH.2.comp hHc⟩, ?_⟩
  have hTC : torusCentralizer (aH ≫ hH) = Dynamic.centralizer χD := by
    apply le_antisymm
    · have := torusCentralizer_le_dynamicCentralizer (aH ≫ hH) π
      rwa [← Category.assoc, hπ, hχH] at this
    · rw [← hHrep.2]
      intro U x hx V b s
      obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.1 hx
      have hc := commute_comp_hom hH (commute_of_mem_center (haHc V s) (b ≫ y))
      rw [Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc]
      exact hc.symm
  rw [hTC]
  -- the inclusion of `DL` is a monomorphism
  obtain ⟨-, CL, fCL, jL, hrepL, hjL, hjiL⟩ := id hiL
  have : IsOpenImmersion jL.hom.hom.left := hjL
  have : Mono fCL.hom.hom := hrepL.1
  have : Mono jL.hom.hom := Over.mono_of_mono_left _
  have : Mono iL.hom.hom := by rw [← hjiL, Grp.comp_hom_hom]; infer_instance
  have : Mono l.hom.hom := by
    have : IsClosedImmersion l.hom.hom.left := hl.isClosedSubgroup
    exact Over.mono_of_mono_left _
  have : Mono p.hom.hom := hp.mono
  have hfm : Mono f.hom.hom := by
    have : Mono (f ≫ i).hom.hom := by
      rw [hf, Grp.comp_hom_hom, Grp.comp_hom_hom]; infer_instance
    rw [Grp.comp_hom_hom] at this
    exact mono_of_mono _ i.hom.hom
  refine ⟨hfm, le_antisymm ?_ ?_⟩
  · -- `DL` centralizes `χD`
    intro U x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.1 hx
    apply mem_centralizer_of_comp i
    rw [hχD, hχZ]
    refine SubgroupFunctor.mem_range.2 ⟨y ≫ iL.hom.hom, ?_⟩
    have := congrArg (fun φ : DL ⟶ G => y ≫ φ.hom.hom) hf
    simp only [Grp.comp_hom_hom, Category.assoc] at this ⊢
    exact this.symm
  · -- the connected group `H` lies in `DL`
    have hLrep : (Dynamic.centralizer χ).IsRepresentedBy (l ≫ p) := ⟨hlpm, hχZ.symm⟩
    have hHG : SubgroupFunctor.range (hH ≫ i) ≤ Dynamic.centralizer χ := by
      intro U x hx
      obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.1 hx
      have hy : y ≫ hH.hom.hom ∈ (Dynamic.centralizer χD).carrier U := by
        rw [← hHrep.2]; exact SubgroupFunctor.mem_range.2 ⟨y, rfl⟩
      have := Dynamic.centralizer_le_comap χD i U hy
      rw [SubgroupFunctor.mem_comap, hχD] at this
      rw [Grp.comp_hom_hom, ← Category.assoc]
      exact this
    set hL := hLrep.liftOfLE (hH ≫ i) hHG with hLdef
    have hLfac : hL ≫ l ≫ p = hH ≫ i := hLrep.liftOfLE_comp _ hHG
    have hLfix : hL ≫ αL.asIso.hom = hL := by
      apply cancel_mono_hom (l ≫ p)
      have e1 : αL.asIso.hom ≫ l ≫ p = l ≫ p ≫ α.asIso.hom := by
        rw [← Category.assoc, ← hαL, Category.assoc, ← hαP]
      have e2 : hL ≫ l ≫ p ≫ α.asIso.hom = (hL ≫ l ≫ p) ≫ α.asIso.hom := by
        simp only [Category.assoc]
      rw [Category.assoc, e1, e2, hLfac, Category.assoc, comp_hom_eq_of_isConnectedFixed hi]
    obtain ⟨hD, hDfac⟩ := exists_lift_of_isConnectedFixed hiL hL hLfix
    have hDf : hD ≫ f = hH := by
      apply cancel_mono_hom i
      rw [Category.assoc, hf, ← Category.assoc, hDfac, hLfac]
    rw [← hHrep.2]
    intro U x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.1 hx
    exact SubgroupFunctor.mem_range.2
      ⟨y ≫ hD.hom.hom, by rw [Category.assoc, ← Grp.comp_hom_hom, hDf]⟩

end Langlands.Endoscopy.Weighted
