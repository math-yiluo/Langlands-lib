import Langlands.GroupScheme.TorsorExcisionPoints

/-! # Extending torsor points across the overlap -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme.FppfTorsor.Excision

variable {S : Scheme.{u}} {G : GroupScheme S} {U K D T W : Over S} {i : K ⟶ U} {j : K ⟶ D}
    (B : Patch G i j)

def Rel (p : T ⟶ total B.P) (q : T ⟶ total B.Q) : Prop :=
  ∃ z : T ⟶ total ((reindex G i).obj B.P), z ≫ proj B.P i = p ∧
    z ≫ push B.e ≫ proj B.Q j = q

variable {B}

lemma Rel.comp {p : T ⟶ total B.P} {q : T ⟶ total B.Q} (h : Rel B p q) (t : W ⟶ T) :
    Rel B (t ≫ p) (t ≫ q) := by
  obtain ⟨z,rfl,rfl⟩ := h
  exact ⟨t ≫ z, Category.assoc .., Category.assoc ..⟩

lemma Rel.act {p : T ⟶ total B.P} {q : T ⟶ total B.Q} (h : Rel B p q) (g : T ⟶ G.X) :
    Rel B (Excision.act B.P g p) (Excision.act B.Q g q) := by
  obtain ⟨z,rfl,rfl⟩ := h
  refine ⟨Excision.act _ g z, act_proj _ _ _ _, ?_⟩
  rw [← Category.assoc, act_push, act_proj, Category.assoc]

variable (s : Square i j)
include s

lemma lift_pair (a : T ⟶ U) (b : T ⟶ D) : ∃ k : T ⟶ K, k ≫ i = a ∧ k ≫ j = b := by
  have e := (Over.w a).trans (Over.w b).symm
  refine ⟨Over.homMk (s.pb.lift _ _ e) ?_, Over.OverMorphism.ext (s.pb.lift_fst _ _ e),
    Over.OverMorphism.ext (s.pb.lift_snd _ _ e)⟩
  rw [← Over.w i, s.pb.lift_fst_assoc, Over.w]

lemma k_ext {k l : T ⟶ K} (e : k ≫ j = l ≫ j) : k = l :=
  Over.OverMorphism.ext (s.pb.hom_ext (congrArg (fun f => f.left) (uniq s (k ≫ i) (l ≫ i)))
    (congrArg (fun f => f.left) e))

lemma rel_right_uniq {p : T ⟶ total B.P} {q q' : T ⟶ total B.Q} (h : Rel B p q)
    (h' : Rel B p q') (e : q ≫ π _ = q' ≫ π _) : q = q' := by
  obtain ⟨z,hz,rfl⟩ := h
  obtain ⟨w,hw,rfl⟩ := h'
  suffices z = w by rw [this]
  apply proj_ext B.P i (hz.trans hw.symm)
  apply k_ext s
  simpa only [Category.assoc, proj_π, push_π_assoc] using e

lemma rel_left_uniq {p p' : T ⟶ total B.P} {q : T ⟶ total B.Q} (h : Rel B p q)
    (h' : Rel B p' q) : p = p' := by
  obtain ⟨z,rfl,hz⟩ := h
  obtain ⟨w,rfl,hw⟩ := h'
  have e := hz.trans hw.symm
  have hπ := congrArg (fun f => f ≫ π B.Q) e
  have ek : z ≫ π _ = w ≫ π _ := by
    apply k_ext s
    simpa only [Category.assoc, proj_π, push_π_assoc] using hπ
  have eq : z ≫ push B.e = w ≫ push B.e := by
    apply proj_ext B.Q j
    · simpa only [Category.assoc] using e
    · simpa only [Category.assoc, push_π] using ek
  have zw := congrArg (fun f => f ≫ push B.e.symm) eq
  simp only [Category.assoc, push_symm, Category.comp_id] at zw
  rw [zw]

variable (B)

lemma right_exists (p : T ⟶ total B.P) (b : T ⟶ D) : ∃ q, q ≫ π B.Q = b ∧ Rel B p q := by
  obtain ⟨k,ha,hb⟩ := lift_pair s (p ≫ π B.P) b
  obtain ⟨z,hz,hk⟩ := proj_lift B.P i p k ha.symm
  refine ⟨_, ?_, z, hz, rfl⟩
  rw [Category.assoc, Category.assoc, proj_π, push_π_assoc, ← Category.assoc, hk, hb]

lemma left_exists (q : T ⟶ total B.Q) (a : T ⟶ U) : ∃ p, p ≫ π B.P = a ∧ Rel B p q := by
  obtain ⟨k,ha,hb⟩ := lift_pair s a (q ≫ π B.Q)
  obtain ⟨z,hz,hk⟩ := proj_lift B.Q j q k hb.symm
  refine ⟨_, ?_, z ≫ push B.e.symm, rfl, ?_⟩
  · rw [Category.assoc, proj_π, Category.assoc, push_π_assoc, ← Category.assoc, hk, ha]
  · rw [Category.assoc, symm_push_assoc, hz]

omit s in
lemma rel_π {p : T ⟶ total B.P} {q : T ⟶ total B.Q} (h : Rel B p q) :
    ∃ k : T ⟶ K, p ≫ π B.P = k ≫ i ∧ q ≫ π B.Q = k ≫ j := by
  obtain ⟨z,rfl,rfl⟩ := h
  exact ⟨z ≫ π _, by rw [Category.assoc, proj_π, Category.assoc], by
    rw [Category.assoc, Category.assoc, proj_π, push_π_assoc, Category.assoc]⟩


variable {B}

def rightPt (p : T ⟶ total B.P) (b : T ⟶ D) := (right_exists B s p b).choose
def leftPt (q : T ⟶ total B.Q) (a : T ⟶ U) := (left_exists B s q a).choose

@[simp, reassoc] lemma rightPt_π (p : T ⟶ total B.P) (b : T ⟶ D) :
    rightPt (B := B) s p b ≫ π B.Q = b := (right_exists B s p b).choose_spec.1

@[simp, reassoc] lemma leftPt_π (q : T ⟶ total B.Q) (a : T ⟶ U) :
    leftPt (B := B) s q a ≫ π B.P = a := (left_exists B s q a).choose_spec.1

lemma rel_right (p : T ⟶ total B.P) (b : T ⟶ D) :
    Rel B p (rightPt s p b) := (right_exists B s p b).choose_spec.2

lemma rel_left (q : T ⟶ total B.Q) (a : T ⟶ U) :
    Rel B (leftPt s q a) q := (left_exists B s q a).choose_spec.2

lemma rightPt_comp (p : T ⟶ total B.P) (b : T ⟶ D) (t : W ⟶ T) :
    t ≫ rightPt (B := B) s p b = rightPt (B := B) s (t ≫ p) (t ≫ b) :=
  rel_right_uniq s ((rel_right s p b).comp t) (rel_right s _ _) (by simp)

lemma leftPt_comp (q : T ⟶ total B.Q) (a : T ⟶ U) (t : W ⟶ T) :
    t ≫ leftPt (B := B) s q a = leftPt (B := B) s (t ≫ q) (t ≫ a) :=
  rel_left_uniq s ((rel_left s q a).comp t) (rel_left s _ _)

def Matches (q : T ⟶ total B.Q) (c : T ⟶ D) (y : T ⟶ total B.Q) : Prop :=
  y ≫ π B.Q = c ∧ (q ≫ π B.Q = c → y = q) ∧ ∀ a : T ⟶ U, Rel B (leftPt s q a) y

lemma matches_comp {q : T ⟶ total B.Q} {c : T ⟶ D} {y : T ⟶ total B.Q}
    (h : Matches (B := B) s q c y) (t : W ⟶ T) (ht : Nonempty (T ⟶ U) ∨ q ≫ π B.Q = c) :
    Matches (B := B) s (t ≫ q) (t ≫ c) (t ≫ y) := by
  have m (a : T ⟶ U) : Rel B (leftPt s (t ≫ q) (t ≫ a)) (t ≫ y) := by
    rw [← leftPt_comp]; exact (h.2.2 a).comp t
  refine ⟨by rw [Category.assoc, h.1], ?_, ?_⟩
  · intro e
    rcases ht with ⟨⟨a⟩⟩ | he
    · exact rel_right_uniq s (m a) (rel_left s _ _) (by rw [e, Category.assoc, h.1])
    · rw [h.2.1 he]
  · intro a
    rcases ht with ⟨⟨a'⟩⟩ | he
    · rw [uniq s a (t ≫ a')]; exact m _
    · rw [h.2.1 he]; exact rel_left s _ _

lemma matches_exists (q : T ⟶ total B.Q) (c : T ⟶ D)
    (h : Nonempty (T ⟶ U) ∨ q ≫ π B.Q = c) : ∃! y, Matches (B := B) s q c y := by
  rcases h with ⟨⟨a⟩⟩ | e
  · let p := leftPt (B := B) s q a
    refine ⟨rightPt (B := B) s p c, ⟨rightPt_π .., ?_, ?_⟩, ?_⟩
    · intro e
      exact rel_right_uniq s (rel_right s _ _) (rel_left s q a) (by rw [rightPt_π, e])
    · intro a'; rw [uniq s a' a]; exact rel_right s _ _
    · intro y hy
      exact rel_right_uniq s (hy.2.2 a) (rel_right s _ _) (by rw [hy.1, rightPt_π])
  · exact ⟨q, ⟨e, fun _ => rfl, rel_left s q⟩, fun _ hy => hy.2.1 e⟩

lemma extend_exists (q : T ⟶ total B.Q) (c : T ⟶ D) :
    ∃! y, ∀ {W : Over S} (t : W ⟶ T), split U (q ≫ π B.Q) c t →
      Matches (B := B) s (t ≫ q) (t ≫ c) (t ≫ y) := by
  let P {W : Over S} (t : W ⟶ T) (y : W ⟶ total B.Q) :=
    split U (q ≫ π B.Q) c t ∧ Matches (B := B) s (t ≫ q) (t ≫ c) y
  have ex {W : Over S} (t : W ⟶ T) (ht : split U (q ≫ π B.Q) c t) : ∃! y, P t y := by
    have hc : Nonempty (W ⟶ U) ∨ (t ≫ q) ≫ π B.Q = t ≫ c := by
      rw [Category.assoc]; exact ht
    obtain ⟨y,hy,hu⟩ := matches_exists (B := B) s _ _ hc
    exact ⟨y, ⟨ht, hy⟩, fun z hz => hu z hz.2⟩
  have nat {W V : Over S} (t : W ⟶ T) (f : V ⟶ W) (y : W ⟶ total B.Q) (h : P t y) :
      P (f ≫ t) (f ≫ y) := by
    refine ⟨(split U (q ≫ π B.Q) c).downward_closed h.1 f, ?_⟩
    rw [Category.assoc, Category.assoc]
    apply matches_comp s h.2
    rw [Category.assoc]; exact h.1
  obtain ⟨y,hy,hu⟩ := glue (split_mem s (q ≫ π B.Q) c) P ex nat
  exact ⟨y, fun t ht => (hy t ht).2, fun z hz => hu z fun t ht => ⟨ht, hz t ht⟩⟩


def extendPt (q : T ⟶ total B.Q) (c : T ⟶ D) := (extend_exists s q c).exists.choose

lemma extendPt_spec (q : T ⟶ total B.Q) (c : T ⟶ D) (t : W ⟶ T)
    (ht : split U (q ≫ π B.Q) c t) : Matches (B := B) s (t ≫ q) (t ≫ c) (t ≫ extendPt s q c) :=
  (extend_exists s q c).exists.choose_spec t ht

lemma extendPt_comp (q : T ⟶ total B.Q) (c : T ⟶ D) (t : W ⟶ T) :
    t ≫ extendPt s q c = extendPt (B := B) s (t ≫ q) (t ≫ c) := by
  apply (extend_exists s (t ≫ q) (t ≫ c)).unique _ (extendPt_spec s _ _)
  intro V f hf
  have h : split U (q ≫ π B.Q) c (f ≫ t) := by
    rcases hf with ⟨⟨a⟩⟩ | he
    · exact Or.inl ⟨a⟩
    · exact Or.inr (by simpa only [Category.assoc] using he)
  simpa only [Category.assoc] using extendPt_spec s q c (f ≫ t) h

@[simp] lemma extendPt_π (q : T ⟶ total B.Q) (c : T ⟶ D) :
    extendPt s q c ≫ π B.Q = c := by
  apply hom_ext (split_mem s (q ≫ π B.Q) c)
  intro W t ht
  rw [← Category.assoc]; exact (extendPt_spec s q c t ht).1

lemma extendPt_self (q : T ⟶ total B.Q) (c : T ⟶ D) (e : q ≫ π B.Q = c) :
    extendPt s q c = q := by
  have h := extendPt_spec s q c (𝟙 _) (Or.inr (by rw [e]))
  simp only [Category.id_comp] at h
  exact h.2.1 e

lemma rel_extend (q : T ⟶ total B.Q) (a : T ⟶ U) (c : T ⟶ D) :
    Rel B (leftPt s q a) (extendPt s q c) := by
  have h := extendPt_spec s q c (𝟙 _) (Or.inl ⟨a⟩)
  simp only [Category.id_comp] at h
  exact h.2.2 a

end Langlands.GroupScheme.FppfTorsor.Excision
