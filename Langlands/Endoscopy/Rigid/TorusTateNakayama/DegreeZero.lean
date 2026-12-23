import Langlands.Endoscopy.Rigid.TorusTateNakayama.Archimedean
import Langlands.Endoscopy.Rigid.KottwitzSplit
import Langlands.Endoscopy.Rigid.TorusLevelEvaluation

/-! # Tate–Nakayama in degree zero for tori -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IntermediateField
open scoped CategoryTheory.MonObj CategoryTheory.MonoidalCategory

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Rigid

open Langlands.GroupScheme Langlands.GroupScheme.TorusPointsTensorGalois
open Langlands.ClassFieldTheory.Local Langlands.GaloisCohomology.Local Tate groupCohomology
open Representation Multiplicative LocalDuality GaloisCohomology ProfiniteCohomology

/-- For a local invariant `inv`, the finite class `[c] ∈ H²(Gal(E/F), E^×)` of a fundamental
cocycle `c` of a level has the class formation properties. -/
theorem Level.isTateClass_finiteCocycle {F K : Type u} [Field F] [Field K] [Algebra F K]
    [IsSepClosure F K] {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    (hinv : IsLocalInvariant F K inv) (i : Level F K) (c : i.Quot → i.Quot → Kˣ)
    (hc : IsFundamentalCocycle inv i c) [Fintype (i.field ≃ₐ[F] i.field)] :
    IsTateClass (unitsRepresentation F i.field)
      (H2π (unitsRepresentation F i.field) (i.finiteCocycle c hc.1 hc.2.1)) := by
  cases hinv with
  | nonarchimedean v t hF h0 =>
    let _ := v
    let _ := t
    have _ := hF
    exact localTateClass finiteInvariantStatement F i.field K _ (i.isFiniteFundamentalClass c hc)
  | archimedean hF =>
    exact i.isTateClass_of_archimedean hF (IsLocalInvariant.archimedean hF)
      (fun y hy => by simp [hy]) c hc

private theorem comm_aux {G : Type*} [CommGroup G] (x y z t u : G) :
    x * u⁻¹ * (y * t⁻¹) = z * u⁻¹ * (y * z⁻¹ * x * t⁻¹) := by
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

set_option maxHeartbeats 1000000 in
/-- **Tate–Nakayama in degree zero** in Kaletha's explicit form: let `c` be a fundamental
cocycle of a level `i = (E/F, n)` whose subgroup fixes `Y = X_*(S)`, and `μ ∈ Y^Γ` (the binder
`mu`). If the `2`-cocycle `(σ, τ) ↦ μ(c(σ, τ))` of `Γ` in `S(K)` is a coboundary, then `μ` is a
norm `∑_{τ ∈ Γ_{E/F}} τ y`. -/
theorem Level.exists_eq_sum_of_isTwoCoboundary {F K : Type u} [Field F] [Field K]
    [Algebra F K] [IsSepClosure F K]
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    (hinv : IsLocalInvariant F K inv) (i : Level F K) (c : i.Quot → i.Quot → Kˣ)
    (hc : IsFundamentalCocycle inv i c) {S : CommGroupScheme (Spec (CommRingCat.of F))}
    (hS : IsTorus S.toGrp)
    (hY : ∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) →
      ∀ m : Ylat F K S, torusAction F K S σ m = m)
    (mu : Ylat F K S) (hmu : ∀ σ : K ≃ₐ[F] K, torusAction F K S σ mu = mu)
    (hcb : IsTwoCoboundary fun σ τ : K ≃ₐ[F] K => cocharacterEval mu (c σ τ)) :
    ∃ y : Ylat F K S, mu = ∑ τ : i.Quot, torusAction F K S (Quotient.out τ) y := by
  classical
  have hE := i.isSplitTorus_field S hS hY
  let _ : Fintype (i.field ≃ₐ[F] i.field) := Fintype.ofFinite _
  let A := unitsRepresentation F i.field
  let D := latticeRepresentation F i.field S
  let a := i.finiteCocycle c hc.1 hc.2.1
  have ha : IsTateClass A (H2π A a) := i.isTateClass_finiteCocycle hinv c hc
  -- normalize the finite cocycle
  let f0 : (i.field ≃ₐ[F] i.field) → A := fun _ => a (1, 1)
  let a' : cocycles₂ A := a - ⟨d₁₂ A f0, d₁₂_apply_mem_cocycles₂ f0⟩
  have ha'v (g h : i.field ≃ₐ[F] i.field) : a' (g, h) = a (g, h) - A.ρ g (a (1, 1)) := by
    change a (g, h) - (A.ρ g (f0 h) - f0 (g * h) + f0 g) = _
    simp only [f0, sub_add_cancel]
  have h0 : a' (1, 1) = 0 := by
    rw [ha'v, map_one, Module.End.one_apply, sub_self]
  have ha' : IsTateClass A (H2π A a') := by
    have hcl : H2π A a' = H2π A a := by
      refine (H2π_eq_iff a' a).mpr ⟨-f0, funext fun x => ?_⟩
      change (d₁₂ A).hom (-f0) x = (a x - (d₁₂ A).hom f0 x) - a x
      rw [map_neg, Pi.neg_apply]
      abel
    rw [hcl]
    exact ha
  -- the cocharacter `mu` over `E`
  have hbij := cocharacterLattice.towerExtension_bijective F i.field K S hE
  obtain ⟨m₀, hm₀⟩ := hbij.2 mu
  have hinvm : m₀ ∈ D.ρ.invariants := by
    refine (Representation.mem_invariants _ _).mpr fun g => ?_
    obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective K g
    apply hbij.1
    rw [hm₀]
    exact (KottwitzSplit.ext_act F i.field K S hE σ m₀).trans (by rw [hm₀, hmu])
  -- the coboundary, shifted by the normalization
  obtain ⟨b, hblc, hb⟩ := hcb
  have hb' : ∀ σ τ : K ≃ₐ[F] K,
      cocharacterEval mu (c σ τ) = σ • b τ * (b (σ * τ))⁻¹ * b σ := hb
  have hcoe (σ τ : K ≃ₐ[F] K) :
      (unitInclusion i.field K
        (a (AlgEquiv.restrictNormalHom i.field σ, AlgEquiv.restrictNormalHom i.field τ))).toMul =
        c σ τ :=
    i.finiteCochain_restrict c hc.1 σ τ
  have hact (σ : K ≃ₐ[F] K) (x : Additive i.fieldˣ) :
      (unitInclusion i.field K (A.ρ (AlgEquiv.restrictNormalHom i.field σ) x)).toMul =
        Units.map (σ : K →* K) (unitInclusion i.field K x).toMul := by
    apply Units.ext
    exact σ.restrictNormal_commutes i.field _
  have h11 : (unitInclusion i.field K (a (1, 1))).toMul =
      c ((1 : K ≃ₐ[F] K) : i.Quot) ((1 : K ≃ₐ[F] K) : i.Quot) := by
    have := hcoe 1 1
    rwa [map_one] at this
  let w := cocharacterEval mu (c ((1 : K ≃ₐ[F] K) : i.Quot) ((1 : K ≃ₐ[F] K) : i.Quot))
  have hsm (σ : K ≃ₐ[F] K) (x : Kˣ) :
      cocharacterEval mu (Units.map (σ : K →* K) x) = σ • cocharacterEval mu x := by
    rw [smul_cocharacterEval, hmu]
  have hkey (σ τ : K ≃ₐ[F] K) : b σ * w⁻¹ * σ • (b τ * w⁻¹) =
      b (σ * τ) * w⁻¹ *
        cocharacterEvalHom (cocharacterLattice.towerExtension F i.field K S
          (⟨m₀, hinvm⟩ : D.ρ.invariants).val)
          (unitInclusion i.field K
            (a' (AlgEquiv.restrictNormalHom i.field σ, AlgEquiv.restrictNormalHom i.field τ))).toMul := by
    change _ = _ * cocharacterEval (cocharacterLattice.towerExtension F i.field K S m₀) _
    rw [hm₀, ha'v, map_sub, toMul_sub, hcoe, hact, h11, div_eq_mul_inv, cocharacterEval_mul,
      cocharacterEval_inv, hsm, hb' σ τ, smul_mul', smul_inv']
    exact comm_aux _ _ _ _ _
  obtain ⟨y, v, hy, -⟩ := KottwitzSplit.section_surj F i.field K S hE hS a' ha' h0
    ⟨m₀, hinvm⟩ (fun σ => b σ * w⁻¹) (hblc.comp fun x => x * w⁻¹) hkey
  refine ⟨cocharacterLattice.towerExtension F i.field K S y, ?_⟩
  change D.ρ.norm y = m₀ at hy
  rw [← hm₀, ← hy]
  have hn : D.ρ.norm y = ∑ g : i.field ≃ₐ[F] i.field, D.ρ g y := by
    simp only [Representation.norm, LinearMap.sum_apply]
  rw [hn, map_sum, ← Equiv.sum_comp i.quotEquiv.toEquiv]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hq : i.quotEquiv τ = AlgEquiv.restrictNormalHom i.field (Quotient.out τ) := by
    rw [← i.quotEquiv_mk, QuotientGroup.out_eq']
  change cocharacterLattice.towerExtension F i.field K S (D.ρ (i.quotEquiv τ) y) = _
  rw [hq]
  exact KottwitzSplit.ext_act F i.field K S hE (Quotient.out τ) y

/-- The degree-zero Tate–Nakayama property of a cochain `c` of a level `i = (E/F, n)` for a torus
`S`: every `Γ`-fixed cocharacter `μ` of `S` (the binder `mu`) for which the `2`-cochain
`(σ, τ) ↦ μ(c(σ, τ))` of `Γ = Gal(K/F)` in `S(K)` is a coboundary is a norm
`∑_{τ ∈ Γ_{E/F}} τ̃ y`, `τ̃` a lift of `τ` to `Γ`. -/
def Level.IsNormOnCoboundaries {F K : Type u} [Field F] [Field K] [Algebra F K]
    [IsSepClosure F K] (i : Level F K) (c : i.Quot → i.Quot → Kˣ)
    (S : CommGroupScheme (Spec (CommRingCat.of F))) : Prop :=
  ∀ mu : Ylat F K S, (∀ σ : K ≃ₐ[F] K, torusAction F K S σ mu = mu) →
    IsTwoCoboundary (fun σ τ : K ≃ₐ[F] K => cocharacterEval mu (c σ τ)) →
    ∃ y : Ylat F K S, mu = ∑ τ : i.Quot, torusAction F K S (Quotient.out τ) y

/-- A fundamental cocycle of a level whose subgroup fixes `X_*(S)` has the degree-zero
Tate–Nakayama property for the torus `S`. -/
theorem Level.isNormOnCoboundaries {F K : Type u} [Field F] [Field K] [Algebra F K]
    [IsSepClosure F K] {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    (hinv : IsLocalInvariant F K inv) (i : Level F K) (c : i.Quot → i.Quot → Kˣ)
    (hc : IsFundamentalCocycle inv i c) {S : CommGroupScheme (Spec (CommRingCat.of F))}
    (hS : IsTorus S.toGrp)
    (hY : ∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) →
      ∀ m : Ylat F K S, torusAction F K S σ m = m) :
    i.IsNormOnCoboundaries c S :=
  fun mu hmu hcb => Level.exists_eq_sum_of_isTwoCoboundary hinv i c hc hS hY mu hmu hcb

end Langlands.Endoscopy.Rigid
