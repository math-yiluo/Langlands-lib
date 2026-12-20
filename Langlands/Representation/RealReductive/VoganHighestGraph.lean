import Langlands.Representation.RealReductive.VoganLoweringHull

/-! # Intertwiners from pairs of highest vectors -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w i
variable {L : Type u} [LieRing L] [LieAlgebra ℂ L]
  {V : Type v} [AddCommGroup V] [Module ℂ V] {W : Type w} [AddCommGroup W] [Module ℂ W]
  (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (ρ : L →ₗ⁅ℂ⁆ Module.End ℂ W)

/-- Every invariant subspace has an invariant complement. -/
def SplitsInvariant : Prop :=
  ∀ U : Submodule ℂ V, (∀ X v, v ∈ U → π X v ∈ U) →
    ∃ T : Submodule ℂ V, IsCompl U T ∧ ∀ X v, v ∈ T → π X v ∈ T

/-- The diagonal action used to generate the relation between two cyclic modules. -/
def pairedAction : L →ₗ⁅ℂ⁆ Module.End ℂ (V × W) where
  toFun X := (π X).prodMap (ρ X)
  map_add' X Y := by ext <;> simp
  map_smul' c X := by ext <;> simp
  map_lie' := by intro X Y; ext <;> simp [LieRing.of_associative_ring_bracket]

variable {π ρ}

theorem relation_intertwiner (hp : SplitsInvariant π) (hq : SplitsInvariant ρ)
    (S : Submodule ℂ (V × W)) (hs : ∀ X v w, (v,w) ∈ S → (π X v,ρ X w) ∈ S) :
    ∃ f : V →ₗ[ℂ] W, (∀ X v, f (π X v) = ρ X (f v)) ∧
      (∀ v w, (v,w) ∈ S → (v,f v) ∈ S) ∧ ∀ v, ∃ u, (u,f v) ∈ S := by
  let U := S.map (LinearMap.fst ℂ V W)
  let K := S.comap (LinearMap.inr ℂ V W)
  obtain ⟨T,ht,hT⟩ := hp U (by
    rintro X _ ⟨⟨v,w⟩,hw,rfl⟩
    exact ⟨_, hs X v w hw, rfl⟩)
  obtain ⟨N,hn,hN⟩ := hq K (by
    intro X w hw
    have hh := hs X 0 w hw
    rw [map_zero] at hh
    exact hh)
  have vert {v w} (hv : v ∈ T) (hw : (v,w) ∈ S) : v = 0 :=
    Submodule.disjoint_def.mp ht.disjoint v ⟨_,hw,rfl⟩ hv
  have uniq {v v' : V} {w w' : W} (h₁ : (v,w) ∈ S) (h₂ : (v',w') ∈ S)
      (hv : v - v' ∈ T) (hw : w ∈ N) (hw' : w' ∈ N) : w = w' := by
    have h : (v - v',w - w') ∈ S := S.sub_mem h₁ h₂
    rw [vert hv h] at h
    exact sub_eq_zero.mp (Submodule.disjoint_def.mp hn.disjoint _ h (N.sub_mem hw hw'))
  have pick (v : V) : ∃ w : W, w ∈ N ∧ ∃ t ∈ T, (v-t,w) ∈ S := by
    obtain ⟨_,t,⟨⟨u,w⟩,hu,rfl⟩,ht',rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp ht.codisjoint v
    obtain ⟨k,n,hk,hn',rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp hn.codisjoint w
    refine ⟨n,hn',t,ht',?_⟩
    have h : (u - 0,k+n-k) ∈ S := S.sub_mem hu (show ((0 : V),k) ∈ S from hk)
    simpa using h
  choose f hf t ht' H using pick
  let F : V →ₗ[ℂ] W := {
    toFun := f
    map_add' := by
      intro a b
      apply uniq (H (a+b)) (show (a-t a+(b-t b),f a + f b) ∈ S from S.add_mem (H a) (H b))
        _ (hf _) (N.add_mem (hf a) (hf b))
      convert T.sub_mem (T.add_mem (ht' a) (ht' b)) (ht' (a+b)) using 1
      abel
    map_smul' := by
      intro c a
      change f (c • a) = c • f a
      apply uniq (H (c • a)) (show (c • (a-t a),c • f a) ∈ S from S.smul_mem c (H a))
        _ (hf _) (N.smul_mem c (hf a))
      rw [smul_sub]
      convert T.sub_mem (T.smul_mem c (ht' a)) (ht' (c • a)) using 1
      abel }
  refine ⟨F,fun X v => ?_,fun v w hw => ?_,fun v => ⟨_,H v⟩⟩
  · apply uniq (H (π X v)) (hs X _ _ (H v)) _ (hf _) (hN X _ (hf v))
    rw [map_sub]
    convert T.sub_mem (hT X _ (ht' v)) (ht' (π X v)) using 1
    abel
  · have h : (v - (v-t v),w-f v) ∈ S := S.sub_mem hw (H v)
    rw [sub_sub_cancel] at h
    simpa [F,vert (ht' v) h] using H v

variable {I : Type i} {b : Module.Basis I ℂ L} {d : I → ℝ} {D : L}

theorem IsRealAdBasis.matching_intertwiner (hd : IsRealAdBasis D b d)
    (hp : SplitsInvariant π) (hq : SplitsInvariant ρ)
    {x : V} {y : W} (hx : x ≠ 0) {z : ℂ} (he : π D x = z • x) (he' : ρ D y = z • y)
    (hu : ∀ i, 0 ≤ d i → ∃ c : ℂ, π (b i) x = c • x ∧ ρ (b i) y = c • y) :
    ∃ f : V →ₗ[ℂ] W, f x = y ∧ (∀ X v, f (π X v) = ρ X (f v)) ∧
      ∀ v, f v ∈ actionHull ρ (ℂ ∙ y) Set.univ := by
  let p := pairedAction π ρ
  let U := ℂ ∙ (x,y)
  let S := actionHull p U Set.univ
  have hU : U ≤ (p D).eigenspace z := by
    apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    exact Module.End.mem_eigenspace_iff.mpr (Prod.ext he he')
  have hb : S ≤ U ⊔ lowerSpectrum (p D) z.re := by
    apply hd.hull_le hU
    intro i hi v hv
    obtain ⟨c,hc,hc'⟩ := hu i hi
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [map_smul,show p (b i) (x,y) = c • (x,y) from Prod.ext hc hc']
    exact U.smul_mem _ (U.smul_mem _ (Submodule.mem_span_singleton_self _))
  obtain ⟨f,hf,hg,hr⟩ := relation_intertwiner hp hq S (fun X _ _ h =>
    actionHull_action (π := p) (Set.mem_univ X) h)
  refine ⟨f,?_,hf,fun v => ?_⟩
  · have ht := hg x y (le_actionHull (Submodule.mem_span_singleton_self _))
    have hm : (x,f x) ∈ (p D).eigenspace z := Module.End.mem_eigenspace_iff.mpr
      (Prod.ext he (by change ρ D (f x) = z • f x; rw [← hf,he,map_smul]))
    obtain ⟨a,ha,l,hl,hl'⟩ := Submodule.mem_sup.mp (hb ht)
    have h0 := Submodule.disjoint_def.mp (eigenspace_disjoint_lowerSpectrum (p D) z) l
      (((p D).eigenspace z).add_mem_iff_right (hU ha) |>.mp (hl' ▸ hm : a + l ∈ (p D).eigenspace z)) hl
    rw [h0,add_zero] at hl'
    rw [hl'] at ha
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp ha
    have hcx : c • x = x := congrArg Prod.fst hc
    have hc1 : c = 1 := (smul_left_injective ℂ hx) (hcx.trans (one_smul ℂ x).symm)
    rw [hc1,one_smul] at hc
    exact congrArg Prod.snd hc.symm
  · obtain ⟨u,hu'⟩ := hr v
    let M := actionHull ρ (ℂ ∙ y) Set.univ
    exact hu' (M.comap (LinearMap.snd ℂ V W))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (le_actionHull (Submodule.mem_span_singleton_self y)))
      (fun X hX _ hw => actionHull_action (π := ρ) hX hw)

end Langlands.RealReductive.VoganLieResolution
