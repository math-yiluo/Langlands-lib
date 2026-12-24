import Langlands.Endoscopy.LocalDuality.InnerFormTorusNormalizerSplitStatement
import Langlands.Endoscopy.LocalDuality.InnerFormH1FiniteGalois

/-! # The torus normalizer of an inner form from a stable maximal torus: proof -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj
open Langlands.GroupTheory.ContinuousH1

universe u

namespace InnerFormTorusNormalizerSplit

variable {Γ H : Type*} [Group Γ] [Group H]

/-- Membership in a subgroup stable under every `act σ` is unchanged by `act σ`. -/
theorem act_mem_iff (act : Γ →* MulAut H) (A : Subgroup H)
    (hA : ∀ σ, ∀ x ∈ A, act σ x ∈ A) (σ : Γ) (x : H) : act σ x ∈ A ↔ x ∈ A :=
  ⟨fun h => act_inv_apply act σ x ▸ hA σ⁻¹ _ h, hA σ x⟩

/-- The normalizer of a stable subgroup is stable. -/
theorem normalizer_stable (act : Γ →* MulAut H) (A : Subgroup H)
    (hA : ∀ σ, ∀ x ∈ A, act σ x ∈ A) (σ : Γ) (n : H)
    (hn : n ∈ Subgroup.normalizer (A : Set H)) :
    act σ n ∈ Subgroup.normalizer (A : Set H) := by
  rw [Subgroup.mem_normalizer_iff] at hn ⊢
  intro h
  have key : act σ n * h * (act σ n)⁻¹ = act σ (n * act σ⁻¹ h * n⁻¹) := by
    rw [map_mul, map_mul, map_inv (act σ) n, act_apply_inv]
  rw [key, act_mem_iff act A hA, ← hn, act_mem_iff act A hA]

/-- The centralizer of a stable subgroup is stable. -/
theorem centralizer_stable (act : Γ →* MulAut H) (A : Subgroup H)
    (hA : ∀ σ, ∀ x ∈ A, act σ x ∈ A) (σ : Γ) (x : H)
    (hx : x ∈ Subgroup.centralizer (A : Set H)) :
    act σ x ∈ Subgroup.centralizer (A : Set H) := by
  rw [Subgroup.mem_centralizer_iff] at hx ⊢
  intro h hh
  have e := hx _ (hA σ⁻¹ h hh)
  calc h * act σ x = act σ (act σ⁻¹ h) * act σ x := by rw [act_apply_inv]
    _ = act σ (act σ⁻¹ h * x) := by rw [map_mul]
    _ = act σ (x * act σ⁻¹ h) := by rw [e]
    _ = act σ x * h := by rw [map_mul, act_apply_inv]

/-- An element centralizing `A` normalizes `A`. -/
theorem mem_normalizer_of_mem_centralizer (A : Subgroup H) (x : H)
    (hx : x ∈ Subgroup.centralizer (A : Set H)) : x ∈ Subgroup.normalizer (A : Set H) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  have hxi : x⁻¹ ∈ Subgroup.centralizer (A : Set H) := inv_mem hx
  rw [Subgroup.mem_centralizer_iff] at hx hxi
  constructor
  · intro hh
    have e : x * h * x⁻¹ = h := by rw [← hx h hh, mul_inv_cancel_right]
    rwa [e]
  · intro hk
    have e := hxi _ hk
    have e' : h = x * h * x⁻¹ := by
      calc h = x⁻¹ * (x * h * x⁻¹) * x := by group
        _ = x * h * x⁻¹ * x⁻¹ * x := by rw [← e]
        _ = x * h * x⁻¹ := by group
    rwa [e']

/-- The normalizer of `A` normalizes the centralizer of `A` in a normal subgroup `B`. -/
theorem conj_mem_centralizer_inf (A B : Subgroup H) (hB : B.Normal) (n : H)
    (hn : n ∈ Subgroup.normalizer (A : Set H)) (x : H)
    (hx : x ∈ Subgroup.centralizer (A : Set H) ⊓ B) :
    n * x * n⁻¹ ∈ Subgroup.centralizer (A : Set H) ⊓ B := by
  rw [Subgroup.mem_inf] at hx ⊢
  refine ⟨?_, hB.conj_mem x hx.2 n⟩
  have hxc := Subgroup.mem_centralizer_iff.mp hx.1
  rw [Subgroup.mem_centralizer_iff]
  intro h hh
  have h' : n⁻¹ * h * n⁻¹⁻¹ ∈ (A : Set H) :=
    (Subgroup.mem_normalizer_iff.mp (inv_mem hn) h).mp hh
  have e := hxc _ h'
  calc h * (n * x * n⁻¹) = n * ((n⁻¹ * h * n⁻¹⁻¹) * x) * n⁻¹ := by group
    _ = n * (x * (n⁻¹ * h * n⁻¹⁻¹)) * n⁻¹ := by rw [e]
    _ = n * x * n⁻¹ * h := by group

end InnerFormTorusNormalizerSplit

open InnerFormTorusNormalizerSplit in
/-- A `⋆`-stable maximal torus and the structure of maximal tori on `K`-points give the
subgroups of `InnerFormTorusNormalizerStatement`, with `N` the normalizer of `T` in `G(K)` and
`C` the centralizer of `T` in `G0`. For Springer's lemma, a cocycle `b` for `⋆` is turned into
the locally constant `c'(σ) = b(σ) c(σ)` with the same central defect; a maximal torus `T'`
stable under the twist by `c'` is `g⁻¹ T g` for some `g`, and then `g b(σ) (σ ⋆ g)⁻¹`
normalizes `T`. -/
theorem innerFormTorusNormalizerSplit : InnerFormTorusNormalizerSplitStatement.{u} := by
  intro hP1 hP2 F K _ _ _ _ _ G Z _ _ z hz c hcl hc
  obtain ⟨S, j, T, hmax, hTpts, hTst, h90⟩ := hP1 F K G Z z hz c hcl hc
  obtain ⟨G0, hG0n, hG0gal, hstr⟩ := hP2 F K G
  obtain ⟨hTG0, hTcomm, hconj, U, hU, hCdec, hTU, hfin, hnil, hUdiv, hTdiv, hTtors⟩ :=
    hstr S j T hmax hTpts
  have hTst' : ∀ σ, ∀ x ∈ T, InnerFormGalois.innerAct z c hz hc σ x ∈ T := hTst
  refine ⟨Subgroup.normalizer (T : Set _), Subgroup.centralizer (T : Set _) ⊓ G0, T, U,
    fun σ n hn => normalizer_stable _ T hTst' σ n hn, fun σ x hx => ?_, hTst, fun x hx => ?_,
    fun t ht => ?_, fun v hv => ?_, fun n hn x hx => conj_mem_centralizer_inf T G0 hG0n n hn x hx,
    fun n hn t ht => (Subgroup.mem_normalizer_iff.mp hn t).mp ht, fun x hx t ht => ?_,
    fun x hx => ?_, hTU, hfin, hnil, hUdiv, hTdiv, hTtors, h90, ?_⟩
  · rw [Subgroup.mem_inf] at hx
    exact Subgroup.mem_inf.mpr ⟨centralizer_stable _ T hTst' σ x hx.1,
      hG0n.conj_mem _ (hG0gal σ x hx.2) (c σ)⟩
  · exact mem_normalizer_of_mem_centralizer T x (Subgroup.mem_inf.mp hx).1
  · exact Subgroup.mem_inf.mpr
      ⟨Subgroup.mem_centralizer_iff.mpr fun h hh => hTcomm h hh t ht, hTG0 ht⟩
  · exact Subgroup.mem_inf.mpr
      ⟨Subgroup.mem_centralizer_iff.mpr fun h hh => (hU v hv).2 h hh, (hU v hv).1⟩
  · exact ((Subgroup.mem_centralizer_iff.mp (Subgroup.mem_inf.mp hx).1) t ht).symm
  · exact hCdec x (Subgroup.mem_inf.mp hx).2
      (Subgroup.mem_centralizer_iff.mp (Subgroup.mem_inf.mp hx).1)
  · intro b hbl hb
    have hc'l : IsLocallyConstant fun σ => b σ * c σ := hbl.mul hcl
    have hc'd : ∀ σ τ : K ≃ₐ[F] K, ∃ x : Z.affinePoints (CommAlgCat.of F K),
        Z.affinePointsTarget z (CommAlgCat.of F K) x =
          (b (σ * τ) * c (σ * τ))⁻¹ * (b σ * c σ * σ • (b τ * c τ)) := by
      intro σ τ
      obtain ⟨x, hx⟩ := hc σ τ
      refine ⟨x, ?_⟩
      rw [hx, hb σ τ, smul_mul']
      group
    obtain ⟨S', j', T', hmax', hT'pts, hT'st, -⟩ :=
      hP1 F K G Z z hz (fun σ => b σ * c σ) hc'l hc'd
    obtain ⟨g, -, hg⟩ := hconj S' j' T' hmax' hT'pts
    have hT'st' : ∀ σ, ∀ x ∈ T',
        InnerFormGalois.innerAct z (fun σ => b σ * c σ) hz hc'd σ x ∈ T' := hT'st
    refine ⟨g, fun σ => ?_⟩
    rw [Subgroup.mem_normalizer_iff]
    intro h
    obtain ⟨u, rfl⟩ : ∃ u, InnerFormGalois.innerAct z c hz hc σ u = h :=
      ⟨_, act_apply_inv _ σ h⟩
    have key : g * b σ * (c σ * σ • g * (c σ)⁻¹)⁻¹ * InnerFormGalois.innerAct z c hz hc σ u *
        (g * b σ * (c σ * σ • g * (c σ)⁻¹)⁻¹)⁻¹ =
        g * InnerFormGalois.innerAct z (fun σ => b σ * c σ) hz hc'd σ (g⁻¹ * u * g) * g⁻¹ := by
      simp only [InnerFormGalois.innerAct_apply, smul_mul', smul_inv']
      group
    rw [key, ← hg, act_mem_iff _ T' hT'st', hg, act_mem_iff _ T hTst',
      show g * (g⁻¹ * u * g) * g⁻¹ = u by group]

end Langlands.Endoscopy.LocalDuality
