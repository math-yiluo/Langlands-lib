import Langlands.Representation.RealReductive.Vogan.CochainComparison
import Langlands.Representation.RealReductive.VoganMixedInduction

/-! # Null homotopies into a termwise coinduced complex -/

noncomputable section
namespace Langlands.Archimedean.HarishChandraPair.ModuleCochainComplex.Comparison
universe u v u' v' w
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  {K' : Type u'} [Group K'] [TopologicalSpace K']
  {L' : Type v'} [LieRing L'] [LieAlgebra ℂ L'] {Q : HarishChandraPair K' L'}
  {A I : ModuleCochainComplex.{u,v,w} P} {B J : ModuleCochainComplex.{u',v',w} Q}

/-- The degreewise null homotopy equation for a map between two complexes. -/
def NullAt (f : Comparison A I) : ℕ → Prop
  | 0 => ∃ a : (A.term 1).Space →ₗ[ℂ] (I.term 0).Space,
      (A.term 1).Intertwines (I.term 0) a ∧ f.app 0 = a.comp (A.d 0)
  | n + 1 => ∃ (a : (A.term (n + 1)).Space →ₗ[ℂ] (I.term n).Space)
      (b : (A.term (n + 2)).Space →ₗ[ℂ] (I.term (n + 1)).Space),
      (A.term (n + 1)).Intertwines (I.term n) a ∧
      (A.term (n + 2)).Intertwines (I.term (n + 1)) b ∧
      f.app (n + 1) = (I.d n).comp a + b.comp (A.d (n + 1))

variable {f : Comparison A I} {n : ℕ}

private theorem NullAt.after_d (h : f.NullAt n) :
    ∃ a : (A.term (n + 1)).Space →ₗ[ℂ] (I.term n).Space,
      (A.term (n + 1)).Intertwines (I.term n) a ∧
      (I.d n).comp (f.app n) = (I.d n).comp (a.comp (A.d n)) := by
  cases n with
  | zero => obtain ⟨a,ha,e⟩ := h; exact ⟨a,ha,by rw [e]⟩
  | succ m =>
    obtain ⟨_,b,_,hb,e⟩ := h
    exact ⟨b,hb,by rw [e,LinearMap.comp_add,← LinearMap.comp_assoc,I.d_comp_d,
      LinearMap.zero_comp,zero_add]⟩

/-- Exactness is only needed in positive degrees in the source. The target
only needs to have injective terms. -/
theorem nullAt (f : Comparison A I) (hex : ∀ m, (A.d m).range = (A.d (m+1)).ker)
    (hinj : ∀ m, (I.term m).IsInjective) (hz : (A.d 0).ker ≤ (f.app 0).ker) (n : ℕ) :
    f.NullAt n := by
  induction n with
  | zero =>
    obtain ⟨a,ha,e⟩ := (hinj 0).extend_from_range (A.d_intertwines 0) (f.int 0) hz
    exact ⟨a,ha,e.symm⟩
  | succ m ih =>
    obtain ⟨a,ha,e⟩ := ih.after_d
    have hk : (A.d (m+1)).ker ≤ (f.app (m+1) - (I.d m).comp a).ker := by
      rw [← hex m,LinearMap.range_le_ker_iff,LinearMap.sub_comp,f.comm,e,LinearMap.comp_assoc,sub_self]
    obtain ⟨b,hb,e'⟩ := (hinj (m+1)).extend_from_range (A.d_intertwines (m+1))
      ((f.int _).sub ((I.d_intertwines m).comp ha)) hk
    exact ⟨a,b,ha,hb,by rw [e',add_sub_cancel]⟩

theorem NullAt.boundary (h : f.NullAt n) (x : (A.term n).Space) (hx : A.d n x = 0) :
    f.app n x ∈ I.boundaries n := by
  cases n with
  | zero =>
    obtain ⟨_,_,e⟩ := h
    rw [e,LinearMap.comp_apply,hx,map_zero]; exact Submodule.zero_mem _
  | succ m =>
    obtain ⟨a,_,_,_,e⟩ := h
    rw [e,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,hx,map_zero,add_zero]
    exact ⟨a x,rfl⟩

variable {i : P.RelativePairHom Q} {hi : i.IsGeometric}

/-- Precompose the homotopy with a test map into its source and lift each
result through the target counit. -/
theorem NullAt.adjoint (h : f.NullAt n) (t : Comparison (B.restrictAlong i hi) A)
    (c : ∀ m, (J.term m).Space →ₗ[ℂ] (I.term m).Space)
    (hc : ∀ m, ModuleRep.IsRightAdjointValue i (I.term m) (J.term m) (c m))
    (hd : ∀ m, (c (m+1)).comp (J.d m) = (I.d m).comp (c m))
    (g : Comparison B J) (hg : ∀ m, (c m).comp (g.app m) = (f.app m).comp (t.app m)) :
    g.NullAt n := by
  have hl {m : ℕ} {a : (A.term (m+1)).Space →ₗ[ℂ] (I.term m).Space}
      (ha : (A.term (m+1)).Intertwines (I.term m) a) :
      ∃ b : (B.term (m+1)).Space →ₗ[ℂ] (J.term m).Space,
        (B.term (m+1)).Intertwines (J.term m) b ∧ (c m).comp b = a.comp (t.app (m+1)) := by
    have ht := ha.comp (t.int (m+1))
    exact ((hc m).2.2.2 (B.term (m+1)) _ ht.1 ht.2).exists
  have hr {m : ℕ} {a : (A.term (m+1)).Space →ₗ[ℂ] (I.term m).Space}
      {b : (B.term (m+1)).Space →ₗ[ℂ] (J.term m).Space}
      (he : (c m).comp b = a.comp (t.app (m+1))) :
      (c m).comp (b.comp (B.d m)) = (a.comp (A.d m)).comp (t.app m) := by
    have ht : (t.app (m+1)).comp (B.d m) = (A.d m).comp (t.app m) := t.comm m
    rw [← LinearMap.comp_assoc,he]
    exact LinearMap.ext fun x => congrArg a (LinearMap.congr_fun ht x)
  cases n with
  | zero =>
    obtain ⟨a,ha,e⟩ := h
    obtain ⟨b,hb,he⟩ := hl ha
    exact ⟨b,hb,(hc 0).intertwiner_ext (g.int 0) (hb.comp (B.d_intertwines 0))
      (by rw [hg,e,hr he])⟩
  | succ m =>
    obtain ⟨a,b,ha,hb,e⟩ := h
    obtain ⟨r,hr',er⟩ := hl ha
    obtain ⟨s,hs,es⟩ := hl hb
    refine ⟨r,s,hr',hs,(hc (m+1)).intertwiner_ext (g.int _)
      (((J.d_intertwines m).comp hr').add (hs.comp (B.d_intertwines (m+1)))) ?_⟩
    rw [hg,e,LinearMap.add_comp,LinearMap.comp_add,hr es]
    have ee : (c (m+1)).comp ((J.d m).comp r) = ((I.d m).comp a).comp (t.app (m+1)) := by
      rw [← LinearMap.comp_assoc,hd,LinearMap.comp_assoc,er]; rfl
    exact congrArg (· + (b.comp (A.d (m+1))).comp (t.app (m+1))) ee.symm

end Langlands.Archimedean.HarishChandraPair.ModuleCochainComplex.Comparison
