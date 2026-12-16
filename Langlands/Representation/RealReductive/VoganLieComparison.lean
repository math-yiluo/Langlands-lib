import Langlands.Representation.RealReductive.VoganLieAcyclic

/-! # Vanishing via a comparison of resolutions on restriction -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution
open VoganLieFree
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v i q w z
variable {L : Type u} [LieRing L] [LieAlgebra ℂ L] {V : Type v} [AddCommGroup V] [Module ℂ V]
  {π : L →ₗ⁅ℂ⁆ Module.End ℂ V} {I : Type i} (C : VoganLieResolution π I)
  {Q : Type q} [LieRing Q] [LieAlgebra ℂ Q] (j : Q →ₗ⁅ℂ⁆ L)
  {W : Type w} [AddCommGroup W] [Module ℂ W] {N : Type z} [AddCommGroup N] [Module ℂ N]
local notation "P" => (I →₀ UniversalEnvelopingAlgebra ℂ L)
local notation "ρ" => action L I

private def onRange (τ : Q →ₗ⁅ℂ⁆ Module.End ℂ W) (σ : Q →ₗ⁅ℂ⁆ Module.End ℂ N)
    (p : W →ₗ[ℂ] N) (hp : ∀ x v, p (τ x v) = σ x (p v)) :
    Q →ₗ⁅ℂ⁆ Module.End ℂ (LinearMap.range p) where
  toFun x := (σ x).restrict (by
    rintro _ ⟨v,rfl⟩
    exact ⟨_,hp x v⟩)
  map_add' x y := LinearMap.ext fun v => Subtype.ext (by
    change σ (x+y) v.val = σ x v.val + σ y v.val
    rw [map_add,LinearMap.add_apply])
  map_smul' c x := LinearMap.ext fun v => Subtype.ext (by
    change σ (c • x) v.val = c • σ x v.val
    rw [map_smul,LinearMap.smul_apply])
  map_lie' {x y} := LinearMap.ext fun v => Subtype.ext (by
    change σ ⁅x,y⁆ v.val = σ x (σ y v.val) - σ y (σ x v.val)
    rw [LieHom.map_lie,LieRing.of_associative_ring_bracket,LinearMap.sub_apply,
      Module.End.mul_apply,Module.End.mul_apply])

theorem lift_into_range [FiniteDimensional ℂ L] [FiniteDimensional ℂ Q] (hi : Function.Injective j)
    (τ : Q →ₗ⁅ℂ⁆ Module.End ℂ W) (σ : Q →ₗ⁅ℂ⁆ Module.End ℂ N)
    (p : W →ₗ[ℂ] N) (hp : ∀ x v, p (τ x v) = σ x (p v))
    (f : P →ₗ[ℂ] N) (hf : ∀ x v, f ((ρ) (j x) v) = σ x (f v))
    (hr : ∀ v, f v ∈ LinearMap.range p) :
    ∃ g : P →ₗ[ℂ] W, (∀ x v, g ((ρ) (j x) v) = τ x (g v)) ∧ ∀ v, p (g v) = f v := by
  let a := onRange τ σ p hp
  have hs : Function.Surjective p.rangeRestrict := by
    rintro ⟨_,v,rfl⟩
    exact ⟨v,rfl⟩
  obtain ⟨g,hg,he⟩ := lift_restriction j τ a p.rangeRestrict hi (fun x v => Subtype.ext (hp x v)) hs
    (f.codRestrict _ hr) (fun x v => Subtype.ext (hf x v))
  exact ⟨g,hg,fun v => congrArg Subtype.val (DFunLike.congr_fun he v)⟩

/-- An auxiliary augmented sequence mapping back to the given resolution by
`Z`. Only the lifting directions of the exactness conditions are required.
The map on augmented objects has a section `s`, expressed via `augmented`. -/
structure Comparison (τ : Q →ₗ⁅ℂ⁆ Module.End ℂ W) (σ : Q →ₗ⁅ℂ⁆ Module.End ℂ N) where
  p : W →ₗ[ℂ] N
  surj : Function.Surjective p
  hp : ∀ x v, p (τ x v) = σ x (p v)
  s : V →ₗ[ℂ] N
  hs : ∀ x v, s (π (j x) v) = σ x (s v)
  d : ℕ → Module.End ℂ W
  hd : ∀ n x v, d n (τ x v) = τ x (d n v)
  exact_zero : ∀ w, p w = 0 → w ∈ LinearMap.range (d 1)
  exact_succ : ∀ n w, d (n+1) w = 0 → w ∈ LinearMap.range (d (n+2))
  Z : W →ₗ[ℂ] P
  hZ : ∀ x w, Z (τ x w) = (ρ) (j x) (Z w)
  chain : ∀ n w, C.d (n+1) (Z w) = Z (d (n+1) w)
  augmented : ∀ w v, p w = s v → C.p (Z w) = v

variable {C j} {τ : Q →ₗ⁅ℂ⁆ Module.End ℂ W} {σ : Q →ₗ⁅ℂ⁆ Module.End ℂ N}
  (F : C.Comparison j τ σ)

private theorem boundary_lift [FiniteDimensional ℂ L] [FiniteDimensional ℂ Q]
    (hi : Function.Injective j) (n : ℕ) (u : Module.End ℂ P)
    (hu : ∀ x v, u ((ρ) (j x) v) = (ρ) (j x) (u v))
    (hr : ∀ v, u v ∈ LinearMap.range (C.d n)) :
    ∃ g : Module.End ℂ P, (∀ x v, g ((ρ) (j x) v) = (ρ) (j x) (g v)) ∧ ∀ v, C.d n (g v) = u v :=
  lift_into_range j hi ((action L I).comp j) ((action L I).comp j) (C.d n) (fun x => C.d_intertwines n (j x)) u hu hr

/-- A homotopy identity in degree `n` on restriction to the smaller algebra. -/
def Comparison.IdentityAt (n : ℕ) : Prop :=
  ∃ (r : P →ₗ[ℂ] W) (h t : Module.End ℂ P),
    (∀ x v, r ((ρ) (j x) v) = τ x (r v)) ∧
    (∀ v, r (C.d (n+1) v) ∈ LinearMap.range (F.d (n+1))) ∧
    (∀ x v, h ((ρ) (j x) v) = (ρ) (j x) (h v)) ∧
    (∀ x v, t ((ρ) (j x) v) = (ρ) (j x) (t v)) ∧
    ∀ v, v = F.Z (r v) + C.d (n+1) (h v) + t (C.d n v)

variable [FiniteDimensional ℂ L] [FiniteDimensional ℂ Q] (hi : Function.Injective j)
include hi

theorem Comparison.identityAt (n : ℕ) : F.IdentityAt n := by
  induction n with
  | zero =>
    obtain ⟨r,hr,he⟩ := lift_restriction j τ σ F.p hi F.hp F.surj (F.s.comp C.p)
      (by intro x v; rw [LinearMap.comp_apply,C.intertwines,F.hs,LinearMap.comp_apply])
    have hp (v : P) : F.p (r v) = F.s (C.p v) := DFunLike.congr_fun he v
    obtain ⟨h,hh,hb⟩ := boundary_lift (C := C) hi 1 (LinearMap.id - F.Z.comp r)
      (by intro x v; simp only [LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,
        hr,F.hZ,map_sub]) (by
        intro v
        rw [C.exact_zero,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,
          map_sub,F.augmented _ _ (hp v),sub_self])
    refine ⟨r,h,0,hr,?_,hh,fun _ _ => (map_zero _).symm,?_⟩
    · intro v
      apply F.exact_zero
      rw [hp,C.p_d,map_zero]
    · intro v
      rw [hb,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,LinearMap.zero_apply]
      abel
  | succ n ih =>
    obtain ⟨r,h,t,hr,hr',hh,_,he⟩ := ih
    obtain ⟨r',hr₁,hr₂⟩ := lift_into_range j hi τ τ (F.d (n+1)) (F.hd (n+1)) (r.comp (C.d (n+1)))
      (by intro x v; rw [LinearMap.comp_apply,C.d_intertwines,hr,LinearMap.comp_apply]) hr'
    obtain ⟨h',hh₁,hh₂⟩ := boundary_lift (C := C) hi (n+2)
      (LinearMap.id - F.Z.comp r' - h.comp (C.d (n+1))) (by
        intro x v
        simp only [LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,hr₁,F.hZ,
          C.d_intertwines,hh,map_sub]) (by
        intro v
        rw [C.exact_succ,LinearMap.mem_ker]
        simp only [LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,map_sub,F.chain,hr₂]
        have h₀ := he (C.d (n+1) v)
        rw [C.d_d,map_zero,add_zero] at h₀
        exact sub_eq_zero.mpr (sub_eq_iff_eq_add'.mpr h₀))
    refine ⟨r',h',h,hr₁,?_,hh₁,hh,?_⟩
    · intro v
      apply F.exact_succ
      rw [hr₂,LinearMap.comp_apply,C.d_d,map_zero]
    · intro v
      simp only [hh₂,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply]
      abel

/-- Vanishing follows when scalar covariants kill the comparison map. -/
theorem Comparison.acyclic {A : LieSubalgebra ℂ L} {χ : Module.Dual ℂ L}
    (ha : A ≤ j.range) (hz : ∀ f ∈ lieCovariants (ρ) A χ, ∀ w, f (F.Z w) = 0) : C.Acyclic A χ := by
  intro n f hf he
  obtain ⟨r,h,t,_,_,_,ht,hid⟩ := F.identityAt hi n
  refine ⟨f.comp t,?_,?_⟩
  · intro x hx v
    obtain ⟨x,rfl⟩ := ha hx
    exact (congrArg f (ht x v)).trans (hf _ hx (t v))
  · apply LinearMap.ext
    intro v
    have hb : f (C.d (n+1) (h v)) = 0 := DFunLike.congr_fun he (h v)
    have he' := congrArg f (hid v)
    rw [map_add,map_add,hz f hf,hb,zero_add,zero_add] at he'
    exact he'.symm

end Langlands.RealReductive.VoganLieResolution
