import Langlands.Stabilization.Local.Weighted.Expansions.Extension

/-! # Change of fibre for the two coefficient maps -/

open Classical Filter Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped TensorProduct

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w x y z

section Linear

variable {D H V U : Type*} [AddCommGroup D] [Module ℂ D]
  [AddCommGroup H] [Module ℂ H] [AddCommMonoid V] [Module ℂ V]
  [AddCommGroup U] [Module ℂ U]

private lemma unique_descent {L : D →ₗ[ℂ] H} {f : D →ₗ[ℂ] V} {g : H →ₗ[ℂ] V}
    (hL : Function.Surjective L) (h : f = g ∘ₗ L) : ∃! g', f = g' ∘ₗ L := by
  refine ⟨g, h, ?_⟩
  intro g' hg'
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := hL y
  exact LinearMap.congr_fun (hg'.symm.trans h) x

private lemma agree_on_support {κ : Type*} (B : Module.Basis κ ℂ D) (x : D)
    (f g : D →ₗ[ℂ] V) (h : ∀ k, B.repr x k ≠ 0 → f (B k) = g (B k)) : f x = g x := by
  rw [← B.linearCombination_repr x]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [h k (Finsupp.mem_support_iff.mp hk)]

private lemma change_then_project (L : D →ₗ[ℂ] H) (u : U →ₗ[ℂ] V)
    {K K' : Submodule ℂ D} {J J' : Submodule ℂ H}
    (h : K ≤ J.comap L) (h' : K' ≤ J'.comap L) (a : K' ≤ K) (b : J' ≤ J)
    (x : U ⊗[ℂ] (D ⧸ K')) :
    (K.mapQ J L h).lTensor V (TensorProduct.map u (K'.mapQ K LinearMap.id a) x) =
    TensorProduct.map u (J'.mapQ J LinearMap.id b) ((K'.mapQ J' L h').lTensor U x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v q =>
    obtain ⟨δ, rfl⟩ := K'.mkQ_surjective q
    rfl

end Linear

set_option maxHeartbeats 900000 in
/-- The ordinary square of MW II.3.6, p. 286, with uniqueness of the descended map. -/
theorem rhoTransport : RhoTransportStatement.{u,v,y,z} := by
  intro A C p q L B G r t κ η D H ht F _ _ _ _ _ N I _ S n J b c hb hc hbc
  have h : orbitalAnn p r ≤ (orbitalAnn q t).comap L := by
    intro δ hδ
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro f
    obtain ⟨g, hg⟩ := ht f
    have e : (orbitalTest q t f).comp L = orbitalTest p r g := D.ext hg
    exact (LinearMap.congr_fun e δ).trans (LinearMap.congr_fun (LinearMap.mem_ker.mp hδ) g)
  let P := ((orbitalAnn p r).mapQ (orbitalAnn q t) L h).lTensor (rationalU F N S n J)
  have hs : P ∘ₗ rationalRhoJ F N p r D S n J b hb = rationalRhoJ F N q t H S n J c hc ∘ₗ L := by
    apply D.ext
    intro j
    rw [LinearMap.comp_apply, LinearMap.comp_apply, rationalRhoJ, Module.Basis.constr_basis]
    let v : rationalU F N S n J := ⟨_, hb j⟩
    let f := (TensorProduct.mk ℂ (rationalU F N S n J) (geometricAt C q ⧸ orbitalAnn q t) v).comp
      (orbitalAnn q t).mkQ
    refine agree_on_support H (L (D j)) f (rationalRhoJ F N q t H S n J c hc) ?_
    intro k hk
    have e : v = (⟨_, hc k⟩ : rationalU F N S n J) := by
      apply Subtype.ext
      change germ F I (rationalClassSum F N S n J (b j)) =
        germ F I (rationalClassSum F N S n J (c k))
      congr 1
      exact Finset.sum_congr rfl fun R hR => by rw [hbc j k hk R hR]
    rw [rationalRhoJ, Module.Basis.constr_basis, ← e]
    rfl
  exact ⟨h, hs, fun hL => unique_descent hL hs⟩

set_option maxHeartbeats 1500000 in
/-- The recursive square of MW II.3.6, pp. 287–288, with uniqueness of the descended map. -/
theorem sigmaTransport : SigmaTransportStatement.{u,v,w,x,y,z} := by
  intro A C p q s d L l hl hf B G r t κ η D H ht F _ _ _ _ _ N I _ S n J b c hb hc hbc
    W _ _ ι _ E S' B' G' r' t' hU ha ha' hL σ τ hστ
  obtain ⟨h, he, _⟩ := rhoTransport A C p q L B G r t κ η D H ht F N I S n J b c hb hc hbc
  refine ⟨h, ?_⟩
  intro P Ψ Φ
  have hs : Ψ = Φ ∘ₗ l := by
    apply LinearMap.ext
    intro δ
    simp only [Ψ, Φ, sigmaJ, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, map_add, map_sum, map_smul]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
    · have hρ := LinearMap.congr_fun he (forgetStable p s δ)
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at hρ
      exact hρ.trans (congrArg _ (LinearMap.congr_fun hf δ))
    · apply congrArg (_ • ·)
      exact (change_then_project L (Submodule.inclusion (hU i)) h (hL i) (ha i) (ha' i)
        (σ i δ)).trans (congrArg _ (LinearMap.congr_fun (hστ i) δ))
  exact ⟨hs, unique_descent hl hs⟩

/-- MW II.3.6, pp. 286–289: both change of fibre formulas and their uniqueness. -/
theorem extensionTransport : ExtensionStatement.{u,v,w,x,y,z} :=
  ⟨rhoTransport, sigmaTransport⟩

end Langlands.Stabilization.Local.Weighted.Expansions
