import Langlands.AlgebraicGeometry.StratifiedMonodromyComponents

/-! # Pointed tests and their behaviour on fibres -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology TopologicalSpace

universe u v
namespace Langlands.AlgebraicGeometry.StratifiedMonodromy
open SectionComponent

variable {X Y Z E H S A B T N C : Scheme.{u}} {k : Type u} [Field k]

/-- The change of source on a pullback of a test cover. -/
def testMap {r : H ⟶ X} {t : Z ⟶ X} (f : E ⟶ X) (i : H ⟶ Z) (hi : i ≫ t = r) :
    pullback r f ⟶ pullback t f :=
  pullback.lift (pullback.fst r f ≫ i) (pullback.snd r f)
    (by rw [Category.assoc, hi, pullback.condition])

@[reassoc (attr := simp)]
lemma testMap_fst {r : H ⟶ X} {t : Z ⟶ X} (f : E ⟶ X) (i : H ⟶ Z) (hi : i ≫ t = r) :
    testMap f i hi ≫ pullback.fst t f = pullback.fst r f ≫ i := pullback.lift_fst ..

@[reassoc (attr := simp)]
lemma testMap_snd {r : H ⟶ X} {t : Z ⟶ X} (f : E ⟶ X) (i : H ⟶ Z) (hi : i ≫ t = r) :
    testMap f i hi ≫ pullback.snd t f = pullback.snd r f := pullback.lift_snd ..

lemma test_square {r : H ⟶ X} {t : Z ⟶ X} (f : E ⟶ X) (i : H ⟶ Z) (hi : i ≫ t = r) :
    IsPullback (testMap f i hi) (pullback.fst r f) (pullback.fst t f) i := by
  refine .of_right ?_ (testMap_fst ..) (IsPullback.of_hasPullback t f).flip
  rw [testMap_snd, hi]
  exact (IsPullback.of_hasPullback r f).flip

lemma lift_section {t : Z ⟶ X} {f : E ⟶ X} {y : Z ⟶ N}
    {b : N ⟶ Z} (hb : b ≫ y = 𝟙 _) {e : N ⟶ E} (h : b ≫ t = e ≫ f) :
    pullback.lift b e h ≫ pullback.fst t f ≫ y = 𝟙 _ := by simp [hb]

lemma component_mono_etale {g : Y ⟶ A} [Smooth g] [QuasiCompact g] [QuasiSeparated g]
    {u : A ⟶ Y} (hu : u ≫ g = 𝟙 _) {v : A ⟶ Y}
    {y : Z ⟶ N} [Smooth y] [IsProper y] {b c : N ⟶ Z} (hb : b ≫ y = 𝟙 _)
    (i : H ⟶ Z) [IsOpenImmersion i] {w : H ⟶ Y} {p : N ⟶ A} (sq : IsPullback w (i ≫ y) g p)
    {b' c' : N ⟶ H} (h : b' ≫ i = b) (h' : b' ≫ w = p ≫ u)
    (hc : c' ≫ i = c) (hc' : c' ≫ w = p ≫ v)
    {t : Z ⟶ X} {r : Y ⟶ X} (ht : w ≫ r = i ≫ t)
    {f : E ⟶ X} [IsFinite f] [Etale f] {e : A ⟶ E}
    (hub : u ≫ r = e ≫ f) (hvc : v ≫ r = e ≫ f)
    (hbt : b ≫ t = (p ≫ e) ≫ f) (hct : c ≫ t = (p ≫ e) ≫ f)
    (R : RadicialStratification p) {n m : N} (hle : R.strata.label (p n) ≤ R.strata.label (p m))
    (hn : pullback.lift c (p ≫ e) hct n ∈ componentSet (pullback.fst t f ≫ y)
      (pullback.lift b (p ≫ e) hbt) (lift_section hb hbt)) :
    pullback.lift c (p ≫ e) hct m ∈ componentSet (pullback.fst t f ≫ y)
      (pullback.lift b (p ≫ e) hbt) (lift_section hb hbt) := by
  let j := testMap f i (r := i ≫ t) rfl
  have : IsOpenImmersion j := MorphismProperty.of_isPullback
    (test_square f i (r := i ≫ t) rfl).flip inferInstance
  have sq' := (test_square f w ht).paste_vert sq
  rw [← Category.assoc, ← testMap_fst f i (show i ≫ t = i ≫ t from rfl)] at sq'
  have h1 : b' ≫ i ≫ t = (p ≫ e) ≫ f := by rw [← Category.assoc, h, hbt]
  have h2 : c' ≫ i ≫ t = (p ≫ e) ≫ f := by rw [← Category.assoc, hc, hct]
  refine component_mono (lift_section hu hub) j sq' (e' := pullback.lift b' (p ≫ e) h1)
    ?_ ?_ (d' := pullback.lift c' (p ≫ e) h2) ?_ (v := pullback.lift v e hvc) ?_ R hle hn
  · apply pullback.hom_ext <;> simp [j, h]
  · apply pullback.hom_ext <;> simp [h']
  · apply pullback.hom_ext <;> simp [j, hc]
  · apply pullback.hom_ext <;> simp [hc']

lemma component_at_field {y : Z ⟶ N} [LocallyOfFiniteType y] {b c : N ⟶ Z}
    (hb : b ≫ y = 𝟙 _) {s : Spec (.of k) ⟶ N} {l : C ⟶ Z} {h : C ⟶ Spec (.of k)}
    (sq : IsPullback l h y s) {d d' : Spec (.of k) ⟶ C} (hd : d ≫ h = 𝟙 _)
    (hl : d ≫ l = s ≫ b) (hl' : d' ≫ l = s ≫ c) :
    d' (IsLocalRing.closedPoint k) ∈ connectedComponent (d (IsLocalRing.closedPoint k)) ↔
      c (s (IsLocalRing.closedPoint k)) ∈ componentSet y b hb := by
  rw [← component_field h d hd,
    ← preimage_componentSet_of_isPullback_locallyOfFiniteType (he := hb) sq hl,
    Set.mem_preimage]
  change (d' ≫ l) (IsLocalRing.closedPoint k) ∈ componentSet y b hb ↔ _
  rw [hl']
  rfl

lemma same_component_test {y : Z ⟶ N} [Smooth y] {t : Z ⟶ X} {b c : N ⟶ Z}
    (hb : b ≫ y = 𝟙 _) {s : Spec (.of k) ⟶ N} {l : C ⟶ Z} {h : C ⟶ Spec (.of k)}
    (sq : IsPullback l h y s) {d d' : Spec (.of k) ⟶ C} (hd : d ≫ h = 𝟙 _)
    (hl : d ≫ l = s ≫ b) (hl' : d' ≫ l = s ≫ c)
    {f : E ⟶ X} [Etale f] {e : N ⟶ E} (hbt : b ≫ t = e ≫ f) (hct : c ≫ t = e ≫ f) :
    SameComponentOver (l ≫ t) f d d' (s ≫ e) ↔
      pullback.lift c e hct (s (IsLocalRing.closedPoint k)) ∈ componentSet (pullback.fst t f ≫ y)
        (pullback.lift b e hbt) (lift_section hb hbt) := by
  have h₁ : d ≫ l ≫ t = (s ≫ e) ≫ f := by rw [← Category.assoc, hl, Category.assoc, hbt, Category.assoc]
  have h₂ : d' ≫ l ≫ t = (s ≫ e) ≫ f := by rw [← Category.assoc, hl', Category.assoc, hct, Category.assoc]
  have sq' := (test_square f l (show l ≫ t = l ≫ t from rfl)).paste_vert sq
  let a := pullback.lift d (s ≫ e) h₁
  let a' := pullback.lift d' (s ≫ e) h₂
  rw [← component_at_field (lift_section hb hbt) sq' (lift_section hd h₁) (d' := a')
    (by apply pullback.hom_ext <;> simp [hl]) (by apply pullback.hom_ext <;> simp [a', hl'])]
  constructor
  · rintro ⟨u, v, hu, hv, hu', hv', hm⟩
    have hu₁ : u = a := pullback.hom_ext (hu.trans (pullback.lift_fst ..).symm)
      (hu'.trans (pullback.lift_snd ..).symm)
    have hv₁ : v = a' := pullback.hom_ext (hv.trans (pullback.lift_fst ..).symm)
      (hv'.trans (pullback.lift_snd ..).symm)
    rwa [hu₁, hv₁] at hm
  · exact fun hm => ⟨a, a', pullback.lift_fst .., pullback.lift_fst ..,
      pullback.lift_snd .., pullback.lift_snd .., hm⟩


lemma regular_square {y : Y ⟶ A} {p : N ⟶ A} (M : NormalizationFamily y p)
    (U : Y.Opens) [IsIso (M.ξ ∣_ (pullback.fst y p ⁻¹ᵁ U))] :
    IsPullback (M.toFamily ∣_ U) ((M.toFamily ⁻¹ᵁ U).ι ≫ M.proj) (U.ι ≫ y) p := by
  let r := pullback.fst y p
  let V := r ⁻¹ᵁ U
  have h := (isPullback_morphismRestrict r U).paste_vert (.of_hasPullback y p)
  have h' : IsPullback (M.ξ ∣_ V) ((M.ξ ⁻¹ᵁ V).ι ≫ M.proj) (V.ι ≫ pullback.snd y p) (𝟙 N) := by
    apply IsPullback.of_horiz_isIso
    constructor
    rw [Category.comp_id, ← Category.assoc, morphismRestrict_ι, Category.assoc]; rfl
  have res := h'.paste_horiz h
  rw [Category.id_comp] at res
  unfold NormalizationFamily.toFamily
  rw [morphismRestrict_comp]
  exact res

lemma marked_lifts {w : Z ⟶ Y} {p : N ⟶ A} {u : A ⟶ Y} {b : N ⟶ Z}
    {U : Y.Opens} (h : b ≫ w = p ≫ u) (hu : Set.range u ⊆ (U : Set Y)) :
    ∃ (u' : A ⟶ U.toScheme) (b' : N ⟶ (w ⁻¹ᵁ U).toScheme),
      u' ≫ U.ι = u ∧ b' ≫ (w ⁻¹ᵁ U).ι = b ∧ b' ≫ (w ∣_ U) = p ≫ u' := by
  let u' := IsOpenImmersion.lift U.ι u (by rwa [Scheme.Opens.range_ι])
  have hu' : u' ≫ U.ι = u := IsOpenImmersion.lift_fac ..
  let sq := isPullback_morphismRestrict w U
  have he : (p ≫ u') ≫ U.ι = b ≫ w := by rw [Category.assoc, hu', h]
  exact ⟨u', sq.lift _ _ he, hu', sq.lift_snd .., sq.lift_fst ..⟩

variable {G : Type v} [Group G]

lemma test_iff {y : Z ⟶ N} [Smooth y] {t : Z ⟶ X} (ρ : G →* Aut (Over.mk y))
    {b : N ⟶ Z} (hb : b ≫ y = 𝟙 _) (g : G) {s : Spec (.of k) ⟶ N}
    {f : E ⟶ X} [Etale f] {e : N ⟶ E} (hbt : b ≫ t = e ≫ f)
    (hct : (b ≫ (ρ g).asIso.hom.left) ≫ t = e ≫ f) {e₀ : Spec (.of k) ⟶ E} (he : s ≫ e = e₀) :
    g ∈ markedPullbackTest (geometricFiberAction y ρ s) (pullback.fst y s ≫ t)
        (pullbackSection y b hb s) f e₀ ↔
      pullback.lift (b ≫ (ρ g).asIso.hom.left) e hct (s (IsLocalRing.closedPoint k)) ∈
        componentSet (pullback.fst t f ≫ y) (pullback.lift b e hbt) (lift_section hb hbt) := by
  subst e₀
  exact same_component_test hb (.of_hasPullback y s) (d := pullbackSection y b hb s)
    (d' := pullbackSection y b hb s ≫ (geometricFiberAction y ρ s g).asIso.hom)
    (pullback.lift_snd ..) (pullback.lift_fst ..) (by simp [pullbackSection, geometricFiberAction_fst]) hbt hct

lemma stabilizer_iff {y : Z ⟶ N} [Smooth y] (ρ : G →* Aut (Over.mk y))
    {b : N ⟶ Z} (hb : b ≫ y = 𝟙 _) (g : G) (s : Spec (.of k) ⟶ N) :
    g ∈ (fiberMonodromyPair y ρ b hb s).2 ↔
      (b ≫ (ρ g).asIso.hom.left) (s (IsLocalRing.closedPoint k)) ∈ componentSet y b hb := by
  exact component_at_field hb (.of_hasPullback y s) (d := pullbackSection y b hb s)
    (d' := pullbackSection y b hb s ≫ (geometricFiberAction y ρ s g).asIso.hom)
    (pullback.lift_snd ..) (pullback.lift_fst ..) (by simp [pullbackSection, geometricFiberAction_fst])

variable {x : X ⟶ Spec (.of k)} {a : A ⟶ Spec (.of k)}
  {q : Y ⟶ pullback a x} (D : MarkedCoverFamily q G)
  {p : N ⟶ A} (M : EquivariantNormalizationFamily D.parameterAction p)

/-- The cover of the fixed curve on a normalized fibre. -/
def cover (s : Spec (.of k) ⟶ N) : pullback M.family.proj s ⟶ X :=
  pullback.fst M.family.proj s ≫ M.family.toFamily ≫ q ≫ pullback.snd a x

lemma cover_mark {b : N ⟶ M.family.Z} (hb : D.IsLift M b)
    {s : Spec (.of k) ⟶ N} (hs : s ≫ p ≫ a = 𝟙 _) :
    pullbackSection M.family.proj b hb.1 s ≫ cover D M s = D.point := by
  unfold pullbackSection cover
  rw [pullback.lift_fst_assoc, Category.assoc, ← Category.assoc b, hb.2,
    Category.assoc, D.constant, ← Category.assoc p, ← Category.assoc s, hs, Category.id_comp]

lemma action_toFamily (g : G) : (M.action g).asIso.hom.left ≫ M.family.toFamily =
    M.family.toFamily ≫ (D.action g).asIso.hom.left := M.equivariant g

lemma action_q (g : G) : (D.action g).asIso.hom.left ≫ q = q := Over.w _

lemma cover_action (s : Spec (.of k) ⟶ N) (g : G) :
    (geometricFiberAction M.family.proj M.action s g).asIso.hom ≫ cover D M s = cover D M s := by
  unfold cover
  rw [← Category.assoc, geometricFiberAction_fst, Category.assoc,
    ← Category.assoc (M.action g).asIso.hom.left,
    action_toFamily, Category.assoc, ← Category.assoc (D.action g).asIso.hom.left, action_q]

variable [SmoothOfRelativeDimension 1 x] [GeometricallyConnected x]
  [LocallyOfFiniteType a] [QuasiCompact a] [IsFinite q] [Flat q] [Surjective q]

lemma family_mono (hx : StacksIsProjective x) (R : RadicialStratification p)
    {b : N ⟶ M.family.Z} (hb : D.IsLift M b)
    {s s' : Spec (.of k) ⟶ N} (hs : s ≫ p ≫ a = 𝟙 _) (hs' : s' ≫ p ≫ a = 𝟙 _)
    (hle : R.strata.label ((s ≫ p) (IsLocalRing.closedPoint k)) ≤
      R.strata.label ((s' ≫ p) (IsLocalRing.closedPoint k))) :
    (fiberMonodromyPair M.family.proj M.action b hb.1 s).2 ≤
      (fiberMonodromyPair M.family.proj M.action b hb.1 s').2 ∧
    ∀ (E : Scheme.{u}) (f : E ⟶ X) [IsFinite f] [Etale f]
      (e : Spec (.of k) ⟶ E), e ≫ f = D.point →
      markedPullbackTest (geometricFiberAction M.family.proj M.action s) (cover D M s)
        (pullbackSection M.family.proj b hb.1 s) f e ⊆
      markedPullbackTest (geometricFiberAction M.family.proj M.action s') (cover D M s')
        (pullbackSection M.family.proj b hb.1 s') f e := by
  have : Smooth M.family.proj := M.family.normalization.2.2.2.1
  have : IsProper M.family.proj := M.family.normalization.2.2.1
  have : IsNoetherian A := stacks_isNoetherian_of_locallyOfFiniteType a
  have := hx.isProper
  have : Smooth x := SmoothOfRelativeDimension.smooth 1 x
  have : IsNoetherian Y := stacks_isNoetherian_of_locallyOfFiniteType (q ≫ pullback.fst a x)
  let U := q ⁻¹ᵁ D.regular
  have : IsNoetherian U.toScheme := stacks_isNoetherian_of_locallyOfFiniteType U.ι
  have hg := smooth_regular D
  have := regular_iso D M hx
  have sq := regular_square M.family U
  obtain ⟨u, b', hu, hb', hbu⟩ := marked_lifts (U := U) hb.2 (by
    rintro _ ⟨z, rfl⟩; exact D.mem ⟨z, rfl⟩)
  have hu' : u ≫ U.ι ≫ q ≫ pullback.fst a x = 𝟙 _ := by rw [← Category.assoc, hu, D.section_eq]
  have aux (g : G) : ∃ (v : A ⟶ U.toScheme) (c' : N ⟶ (M.family.toFamily ⁻¹ᵁ U).toScheme),
      v ≫ U.ι = D.mark ≫ (D.action g).asIso.hom.left ∧
      c' ≫ (M.family.toFamily ⁻¹ᵁ U).ι = b ≫ (M.action g).asIso.hom.left ∧
      c' ≫ (M.family.toFamily ∣_ U) = p ≫ v := by
    apply marked_lifts
    · rw [Category.assoc, action_toFamily, ← Category.assoc, hb.2, Category.assoc]
    · rintro _ ⟨z, rfl⟩
      change ((D.mark ≫ (D.action g).asIso.hom.left) ≫ q) z ∈ D.regular
      rw [Category.assoc, action_q]
      exact D.mem ⟨z, rfl⟩
  let n := s (IsLocalRing.closedPoint k)
  let m := s' (IsLocalRing.closedPoint k)
  have hle' : R.strata.label (p n) ≤ R.strata.label (p m) := hle
  constructor
  · intro g h
    obtain ⟨v, c', _, hc', hcv⟩ := aux g
    rw [stabilizer_iff] at h ⊢
    exact component_mono hu' _ sq hb' hbu hc' hcv R hle' h
  · intro E f _ _ e he g h
    obtain ⟨v, c', hv, hc', hcv⟩ := aux g
    let t := M.family.toFamily ≫ q ≫ pullback.snd a x
    let r := U.ι ≫ q ≫ pullback.snd a x
    have ht : (M.family.toFamily ∣_ U) ≫ r = (M.family.toFamily ⁻¹ᵁ U).ι ≫ t := by
      unfold r t
      rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
    have hub : u ≫ r = (a ≫ e) ≫ f := by
      unfold r; rw [← Category.assoc, hu, D.constant, Category.assoc, he]
    have hvc : v ≫ r = (a ≫ e) ≫ f := by
      unfold r; rw [← Category.assoc, hv, Category.assoc, ← Category.assoc (D.action g).asIso.hom.left,
        action_q, D.constant, Category.assoc, he]
    have hbt : b ≫ t = (p ≫ a ≫ e) ≫ f := by
      unfold t; rw [← Category.assoc, hb.2, Category.assoc, D.constant, Category.assoc, Category.assoc, he]
    have hct : (b ≫ (M.action g).asIso.hom.left) ≫ t = (p ≫ a ≫ e) ≫ f := by
      rw [← hbt, Category.assoc]
      unfold t
      rw [← Category.assoc (M.action g).asIso.hom.left, action_toFamily, Category.assoc,
        ← Category.assoc (D.action g).asIso.hom.left, action_q]
    have he₁ : s ≫ p ≫ a ≫ e = e := by rw [← Category.assoc p, ← Category.assoc s, hs, Category.id_comp]
    have he₂ : s' ≫ p ≫ a ≫ e = e := by rw [← Category.assoc p, ← Category.assoc s', hs', Category.id_comp]
    apply (test_iff M.action hb.1 g hbt hct he₂).mpr
    exact component_mono_etale hu' hb.1 _ sq hb' hbu hc' hcv ht hub hvc hbt hct R hle'
      ((test_iff M.action hb.1 g hbt hct he₁).mp h)

end Langlands.AlgebraicGeometry.StratifiedMonodromy


