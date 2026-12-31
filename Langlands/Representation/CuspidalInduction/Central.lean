import Langlands.Representation.CuspidalInduction.PurePart
/-! Central idempotents and whole isotypic components. The carrier of
the smooth representation need not have a topology or be admissible. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open CategoryTheory Langlands Langlands.SmoothRep Langlands.Compact Langlands.Parahoric.Coefficients
universe u v
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [Module κ V]

def CommutesWith (π : Representation κ G V) (P : Module.End κ V) : Prop :=
  ∀ g v, P (π g v) = π g (P v)

structure Central (π : Representation κ G V) (P : Module.End κ V) : Prop where
  equivariant : CommutesWith π P
  idem : ∀ v, P (P v) = P v
  commutes : ∀ T : Module.End κ V, CommutesWith π T → ∀ v, P (T v) = T (P v)

namespace Central
variable {π : Representation κ G V} {P Q : Module.End κ V}

theorem fixes (h : Central π P) {v : V} (hv : v ∈ P.range) : P v = v := by
  obtain ⟨u,rfl⟩ := hv
  exact h.idem u

def sub (h : Central π P) : Subrepresentation π where
  toSubmodule := P.range
  apply_mem_toSubmodule := by
    rintro g _ ⟨v,rfl⟩
    exact ⟨π g v,h.equivariant g v⟩

theorem smaller (h : Central π P) (q : Central π Q) (le : Q.range ≤ P.range) :
    (∀ v, Q (P v) = Q v) ∧ ∀ v, P (Q v) = Q v := by
  have k (v : V) := h.fixes (le (show Q v ∈ Q.range from ⟨v,rfl⟩))
  exact ⟨fun v => (h.commutes Q q.equivariant v).symm.trans (k v),fun v => k v⟩

theorem unique (h : Central π P) (q : Central π Q) (same : P.range = Q.range) : P = Q := by
  apply LinearMap.ext
  intro v
  exact ((q.smaller h same.le).1 v).symm.trans ((h.smaller q same.ge).2 v)

theorem meet (h : Central π P) (q : Central π Q) : Central π (P.comp Q) where
  equivariant g v := by rw [LinearMap.comp_apply,LinearMap.comp_apply,q.equivariant g v,h.equivariant g]
  idem v := by
    simp only [LinearMap.comp_apply]
    rw [← h.commutes Q q.equivariant,q.idem,h.idem]
  commutes T ht v := by simp only [LinearMap.comp_apply,q.commutes T ht,h.commutes T ht]

theorem overlap (h : Central π P) (q : Central π Q) :
    (P.comp Q).range = P.range ⊓ Q.range := by
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨⟨Q x,rfl⟩,⟨P x,(h.commutes Q q.equivariant x).symm⟩⟩
  intro hv
  exact ⟨v,by rw [LinearMap.comp_apply,q.fixes hv.2,h.fixes hv.1]⟩

/-- If a smaller group already imposed centrality, only equivariance
for the larger group remains to be checked. -/
theorem enlarge {K J : Subgroup G} (le : K ≤ J) (h : Central (π.comp K.subtype) P)
    (eq : CommutesWith (π.comp J.subtype) P) : Central (π.comp J.subtype) P :=
  ⟨eq,h.idem,fun T e => h.commutes T (fun g => e ⟨g.val,le g.property⟩)⟩

end Central

namespace Components
variable [TopologicalSpace G] {N : S κ G}

def selected (N : S κ G) (P : Module.End κ N) (T : S κ G) : Prop :=
  ∃ f : T ⟶ N, ∃ x : T, P (hom f x) ≠ 0

def Isotypic (N : S κ G) (P : Module.End κ N) : Prop :=
  ∀ T : S κ G, T.IsIrreducible →
    (∀ f : T ⟶ N, ∀ x : T, P (hom f x) = hom f x) ∨
    (∀ f : T ⟶ N, ∀ x : T, P (hom f x) = 0)

theorem rejected {P : Module.End κ N} {T : S κ G} (hn : ¬ selected N P T)
    (f : T ⟶ N) (x : T) : P (hom f x) = 0 :=
  by_contra fun ne => hn ⟨f,x,ne⟩

def arrow {P : Module.End κ N} (h : CommutesWith N.representation P) : N ⟶ N :=
  ofHom { toLinearMap := P
          isIntertwining' g := LinearMap.ext (h g) }

variable [IsTopologicalGroup G] [CompactSpace G] (hG : InvertibleProOrder κ G)
include hG

theorem on_copy {P : Module.End κ N} (h : Central N.representation P)
    {T : S κ G} (hi : T.IsIrreducible) (keep : selected N P T)
    (i : T ⟶ N) (v : T) : P (hom i v) = hom i v := by
  obtain ⟨f,x,hx⟩ := keep
  let _ : T.representation.IsIrreducible := hi
  let a := f ≫ arrow h.equivariant
  have nz : hom a ≠ 0 := by
    intro he
    apply hx
    change hom a x = 0
    rw [he]
    rfl
  have inj := (_root_.Representation.IsIrreducible.injective_or_eq_zero (hom a)).resolve_right nz
  obtain ⟨g,hg⟩ := extend_map hG a inj (𝟙 T)
  let b := hom (g ≫ i)
  have hb : b (P (hom f v)) = hom i v := congrArg (hom i) (hg v)
  have e := h.commutes b.toLinearMap (fun u => b.isIntertwining _ _ u) (P (hom f v))
  change P (b (P (hom f v))) = b (P (P (hom f v))) at e
  rw [h.idem,hb] at e
  exact e

theorem scalar {P : Module.End κ N} (h : Central N.representation P) : Isotypic N P := by
  intro T hi
  by_cases keep : selected N P T
  · exact Or.inl (on_copy hG h hi keep)
  · exact Or.inr (rejected keep)

theorem from_scalar {P : Module.End κ N} (h : Isotypic N P) : Central N.representation P := by
  constructor
  · intro g
    change ∀ v, P (N.representation g v) = N.representation g (P v)
    have eq : P.comp (N.representation g) = (N.representation g).comp P := by
      apply Components.ext N hG
      intro T hi i x
      rw [LinearMap.comp_apply,LinearMap.comp_apply,← (hom i).isIntertwining _ _ g x]
      rcases h T hi with l|r
      · rw [l,l,(hom i).isIntertwining]
      · rw [r,r,map_zero]
    exact LinearMap.congr_fun eq
  · have eq : P.comp P = P := by
      apply Components.ext N hG
      intro T hi i x
      rw [LinearMap.comp_apply]
      rcases h T hi with l|r
      · rw [l,l]
      · rw [r,map_zero]
    exact LinearMap.congr_fun eq
  · intro A ha
    have eq : P.comp A = A.comp P := by
      apply Components.ext N hG
      intro T hi i x
      let j := i ≫ arrow ha
      change P (hom j x) = A (P (hom i x))
      rcases h T hi with l|r
      · rw [l,l]
        rfl
      · rw [r,r,map_zero]
    exact LinearMap.congr_fun eq

theorem isotypic_iff (P : Module.End κ N) : Isotypic N P ↔ Central N.representation P :=
  ⟨from_scalar hG,scalar hG⟩

end Components
end CuspidalInduction
