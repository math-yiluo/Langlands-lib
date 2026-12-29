import Langlands.Stabilization.Descent.DescentFirst

/-! # The first adelic comparison in the reverse inclusion -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.Descent

open GroupScheme TwistedElliptic Endoscopy.LocalDuality Endoscopy.StableOrbit
  Endoscopy.TwistedConjugacy DescentDiagonal DescentInclusion DescentFirst

open scoped TwistedElliptic.Adelic

universe u v

section
variable {Γ I H S A B : Type u} [Group Γ] [TopologicalSpace Γ] [Group I] [Group H]
  [Group S] [Group A] [CommGroup B] [MulDistribMulAction Γ I] [MulDistribMulAction Γ H]
  [MulDistribMulAction Γ S] [MulDistribMulAction Γ A] [MulDistribMulAction Γ B]

private theorem central_conjugate (D : DescentInclusion Γ I H) (π : S →* I)
    (hπ : ∀ (σ : Γ) a, π (σ • a) = σ • π a)
    (hc : (Subgroup.center I).comap π ≤ Subgroup.center S)
    (Y : H) (a j : S) (ζ : I) (g : fixedGroup Γ H) (σ : Γ)
    (hY : ∃ z ∈ Subgroup.center I, boundary Γ Y σ = D.j (π a * z))
    (hζ : ζ ∈ Subgroup.center I)
    (hy : boundary Γ (D.j (π j * ζ) * Y * g.val) σ ∈ (Subgroup.center I).map D.j) :
    j * a * (σ • j)⁻¹ ∈ Subgroup.center S := by
  obtain ⟨z, hz, h⟩ := hY
  obtain ⟨w, hw, he⟩ := hy
  have hw' : w = π j * ζ * (π a * z) * (σ • (π j * ζ))⁻¹ := by
    apply D.inj
    rw [he, map_mul D.j (π j * ζ * (π a * z)), map_mul D.j (π j * ζ), ← h,
      map_inv, D.equivariant]
    simp only [boundary, smul_mul', g.property σ]
    group
  -- Passing to I/Z(I) removes both the choice of lift and the central error in ∂Y.
  let q := QuotientGroup.mk' (Subgroup.center I)
  have hq (t : I) (ht : t ∈ Subgroup.center I) : q t = 1 :=
    (QuotientGroup.eq_one_iff t).mpr ht
  have hwq := hq w hw
  simp only [hw', smul_mul', map_mul, map_inv, hq _ hζ, hq _ hz,
    hq _ (stable_center σ ζ hζ), mul_one] at hwq
  apply hc
  change π _ ∈ Subgroup.center I
  apply (QuotientGroup.eq_one_iff _).mp
  change q (π _) = 1
  simpa only [map_mul, map_inv, hπ] using hwq

omit [TopologicalSpace Γ] in
private theorem diagonal_error (diag : S →* A) (hdiag : ∀ (σ : Γ) s, diag (σ • s) = σ • diag s)
    (hc : (Subgroup.center S).map diag ≤ Subgroup.center A) (m b : A) (a j : S) (σ : Γ)
    (h : diag a = m * b⁻¹ * (σ • m)⁻¹) (hj : j * a * (σ • j)⁻¹ ∈ Subgroup.center S) :
    (diag j * m)⁻¹ * (σ • (diag j * m)) * b ∈ (Subgroup.center S).map diag := by
  let x := diag j * m
  let t := diag (j * a * (σ • j)⁻¹)⁻¹
  have ht : t ∈ (Subgroup.center S).map diag :=
    ⟨_, (Subgroup.center S).inv_mem hj, rfl⟩
  have he : x⁻¹ * (σ • x) * b = x⁻¹ * t * x := by
    unfold t x
    rw [map_inv, map_mul, map_inv, map_mul, hdiag, h, smul_mul']
    group
  change x⁻¹ * (σ • x) * b ∈ _
  rw [he, Subgroup.mem_center_iff.mp (hc ht), inv_mul_cancel_right]
  exact ht

private theorem torus_cocycle (e : B →* A) (he : Function.Injective e)
    (heq : ∀ (σ : Γ) b, e (σ • b) = σ • e b) (x : A)
    (hl : IsLocallyConstant (fun σ : Γ => σ • x))
    (β : Γ → B) (Z : Subgroup B)
    (h : ∀ σ : Γ, x⁻¹ * (σ • x) * e (β σ) ∈ Z.map e) :
    ∃ ψ : Cocycle Γ B, IsLocallyConstant ψ.val ∧
      ∀ σ, e (ψ.val σ) = x⁻¹ * (σ • x) ∧ ψ.val σ * β σ ∈ Z := by
  have hex (σ : Γ) : ∃ b, e b = x⁻¹ * (σ • x) ∧ b * β σ ∈ Z := by
    obtain ⟨z, hz, hz'⟩ := h σ
    exact ⟨z * (β σ)⁻¹, by rw [map_mul, map_inv, hz', mul_inv_cancel_right],
      by rw [inv_mul_cancel_right]; exact hz⟩
  choose f hf hz using hex
  have hc (σ τ : Γ) : f (σ * τ) = f σ * σ • f τ := by
    apply he
    rw [hf, map_mul, heq, hf, hf, mul_smul, smul_mul', smul_inv']
    group
  refine ⟨⟨f, hc⟩, ?_, fun σ => ⟨hf σ, hz σ⟩⟩
  apply IsLocallyConstant.desc f e _ he
  rw [show e ∘ f = fun σ : Γ => x⁻¹ * σ • x from funext hf]
  exact hl.comp (fun t => x⁻¹ * t)

private theorem local_comparison {Δ U : Type u} [Group Δ] [CommGroup U]
    [MulDistribMulAction Δ U] [MulDistribMulAction Δ A] (j : U →* A)
    (hj : Function.Injective j) (he : ∀ (σ : Δ) b, j (σ • b) = σ • j b)
    (x : A) (ξ c d : U) (σ : Δ) (hc : j c = boundary Δ (x * j ξ) σ)
    (hz : j c ∈ Subgroup.center A) (hd : j d = (x⁻¹ * (σ • x))⁻¹) :
    d = ξ⁻¹ * c * (σ • ξ) := by
  have h : c = ξ * (σ • ξ)⁻¹ * d := by
    apply hj
    calc
      _ = x⁻¹ * j c * x := by rw [Subgroup.mem_center_iff.mp hz, inv_mul_cancel_right]
      _ = _ := by
        rw [hc, boundary, smul_mul', map_mul, map_mul, map_inv, he, hd]
        group
  rw [h, ← mul_assoc ξ⁻¹, inv_mul_cancel_left, mul_comm _ d, inv_mul_cancel_right]

end

private theorem compare_class {F : Type u} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {e : TorusPoints T →* Points G} (P : Place e) (x : Points G)
    (ψ : Cocycle (Gal F) (TorusPoints T)) (hl : IsLocallyConstant ψ.val)
    (hp : ∀ σ, e (ψ.val σ) = x⁻¹ * (σ • x))
    (a : LocallyConstantH1 (Gal F) (TorusPoints T)) (h : P.Represents x a) :
    P.restrict a = P.restrict (lcClass (invCocycle ψ) (hl.comp Inv.inv)) := by
  obtain ⟨ξ, c, _, ha, hc⟩ := h
  rw [ha]
  refine Quotient.sound ⟨ξ, fun σ => ?_⟩
  change P.loc (ψ.val (P.ρ σ))⁻¹ = ξ⁻¹ * c.val σ * (σ • ξ)
  apply local_comparison P.j P.inj P.equivJ (P.ev x) ξ _ _ σ (hc σ).1 (hc σ).2
  rw [P.square, map_inv, hp, map_inv, map_mul, map_inv, P.equiv]

/-- MW VII.7.7(15) and the formula for the first component. -/
theorem descentFirst : DescentFirstStatement.{u,v} := by
  intro F _ _ G _ _ T I H _ _ _ _ D π e m α β Y j ζ g hπ hc he heq hZ hT ha hY hζ hy
  let x := Adelic.diagonal G j * m
  have h (σ : Gal F) : x⁻¹ * (σ • x) * e (β σ) ∈ DescentDiagonal.center G :=
    diagonal_error (Adelic.diagonal G) (fun σ t => (Adelic.action_diagonal G σ t).symm)
      hZ m _ _ j σ (ha σ) (central_conjugate D π hπ hc Y _ j ζ g σ (hY σ) hζ (hy σ))
  have hl : IsLocallyConstant (fun σ : Gal F => σ • x) :=
    TensorGaloisPoint.conjugate_isLocallyConstant F (AlgebraicClosure F) 𝔸[F] G x
  obtain ⟨ψ, hψ, ht⟩ := torus_cocycle e he heq x hl β (Adelic.diagonal T.toGrp).range
    (fun σ => hT (h σ))
  -- Project the inverse cocycle. The original β need only be a cochain.
  let b := mapCocycle (Adelic.proj T) (Γ := Gal F) (fun _ _ => rfl) (invCocycle ψ)
  have hb : IsLocallyConstant b.val := (hψ.comp Inv.inv).comp (Adelic.proj T)
  refine ⟨ψ, hψ, fun σ => ⟨(ht σ).1, by rw [(ht σ).1]; exact h σ⟩, b, ?_, hb, ?_⟩
  · intro σ
    have hm : Adelic.proj T (ψ.val σ * β σ) = 1 := (QuotientGroup.eq_one_iff _).mpr (ht σ).2
    rw [map_mul] at hm
    change Adelic.proj T (ψ.val σ)⁻¹ = _
    rw [map_inv, inv_eq_of_mul_eq_one_right hm]
  · intro V P hinj a hrep
    have hclass : a = lcClass (invCocycle ψ) (hψ.comp Inv.inv) := by
      apply hinj
      funext v
      exact compare_class (P v) x ψ hψ (fun σ => (ht σ).1) a (hrep v)
    rw [hclass]
    rfl

end Langlands.Stabilization.Descent
