import Langlands.Endoscopy.Rigid.GerbeStatement
import Langlands.Endoscopy.Rigid.TransgressionProof
import Langlands.Endoscopy.Rigid.UFirstCohomology

/-! # Automorphisms of an extension of `Γ` by `u` are inner by `u`

Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), §3.2: an
automorphism of an extension `W` of `Γ` by `u` inducing the identity on `u` and on `Γ` is
conjugation by an element of `u`, because `H¹(Γ, u) = 0`. This file proves that
`UFirstCohomologyVanishingStatement` implies `ExtensionAutomorphismStatement`, and deduces
`ExtensionAutomorphismStatement` from `uFirstCohomologyVanishing`.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.Topology

universe u

/-- `H¹(Γ, u) = 0` implies that the automorphisms of an extension of `Γ` by `u` inducing the
identity on `u` and on `Γ` are inner by elements of `u` (Kaletha 2016, §3.2). -/
theorem extensionAutomorphism_of_firstCohomologyVanishing
    (hH1 : UFirstCohomologyVanishingStatement.{u}) : ExtensionAutomorphismStatement.{u} := by
  intro F K _ _ _ _ inv hinv W e he hincl hproj
  have : T2Space (K ≃ₐ[F] K) := krullTopology_t2
  have : CompactSpace (U F K) := Transgression.compactSpace_U
  -- `w ↦ e(w) w⁻¹` takes values in `u`.
  have hker : ∀ w, ∃ y : U F K, W.incl y = e w * w⁻¹ := fun w => by
    have : e w * w⁻¹ ∈ W.proj.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hproj, mul_inv_cancel]
    rw [← W.range_incl] at this
    exact this
  choose g hg using hker
  -- `g` is continuous, since `W.incl` is a closed embedding (`u(K)` is compact).
  have hemb : IsEmbedding W.incl :=
    (W.continuous_incl.isClosedEmbedding W.injective_incl).isEmbedding
  have hgc : Continuous g := by
    rw [hemb.continuous_iff]
    have : (W.incl ∘ g) = fun w => e w * w⁻¹ := funext hg
    rw [this]
    exact he.mul continuous_inv
  -- `g` is constant on the fibres of `W.proj`.
  have hfib : ∀ w w', W.proj w = W.proj w' → g w = g w' := by
    intro w w' hww'
    have : w⁻¹ * w' ∈ W.proj.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hww', inv_mul_cancel]
    rw [← W.range_incl] at this
    obtain ⟨z, hz⟩ := this
    have hw' : w' = w * W.incl z := by rw [hz, mul_inv_cancel_left]
    apply W.injective_incl
    rw [hg, hg, hw', map_mul, hincl, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  -- The crossed homomorphism `c : Γ → u(K)`.
  let s : (K ≃ₐ[F] K) → W.carrier := Function.surjInv W.surjective_proj
  have hs : ∀ σ, W.proj (s σ) = σ := Function.surjInv_eq W.surjective_proj
  let c : (K ≃ₐ[F] K) → U F K := fun σ => g (s σ)
  have hgc' : ∀ w, g w = c (W.proj w) := fun w => hfib _ _ (hs _).symm
  have hcc : Continuous c := by
    rw [(IsQuotientMap.of_surjective_continuous W.surjective_proj W.continuous_proj).continuous_iff]
    have : c ∘ W.proj = g := funext fun w => (hgc' w).symm
    rw [this]
    exact hgc
  have hcocycle : ∀ σ τ, c (σ * τ) = c σ * σ • c τ := by
    intro σ τ
    have h1 : c (σ * τ) = g (s σ * s τ) := by rw [hgc', map_mul, hs, hs]
    have h2 : W.incl (σ • c τ) = s σ * W.incl (c τ) * (s σ)⁻¹ := by rw [W.conj_incl, hs]
    rw [h1]
    apply W.injective_incl
    rw [hg, map_mul e, map_mul W.incl, h2]
    change _ = W.incl (g (s σ)) * (s σ * W.incl (g (s τ)) * (s σ)⁻¹)
    rw [hg, hg]
    group
  obtain ⟨x, hx⟩ := hH1 F K inv hinv c hcc hcocycle
  refine ⟨x⁻¹, fun w => ?_⟩
  have h1 : e w * w⁻¹ = (W.incl x)⁻¹ * (w * W.incl x * w⁻¹) := by
    rw [← hg, hgc', hx, map_mul, map_inv, ← W.conj_incl]
  have h2 : e w = (e w * w⁻¹) * w := by group
  rw [h2, h1, map_inv, inv_inv]
  group

/-- An automorphism of an extension of `Γ` by `u` inducing the identity on `u` and on `Γ` is
conjugation by an element of `u` (Kaletha 2016, §3.2). -/
theorem extensionAutomorphism : ExtensionAutomorphismStatement.{u} :=
  extensionAutomorphism_of_firstCohomologyVanishing uFirstCohomologyVanishing

end Langlands.Endoscopy.Rigid
