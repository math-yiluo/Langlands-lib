import Langlands.Stabilization.Geometric.UnipotentResidual
import Langlands.Stabilization.Geometric.InvariantGeneration
import Langlands.Stabilization.Geometric.Descent.UnipotentCoordinates

/-! # Contraction of the elliptic distribution at an enlarged set of places -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r t

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)}

namespace CoefficientCase.Enlargement

variable (Y : A.Enlargement S)

/-- On elliptic products, a central semisimple part modulo `Z` equal to the identity
at the original places stays equal to the identity at the enlarged set. -/
def IdentityProducts : Prop :=
  ∀ μ ∈ A.D.Γunip, ∀ k, Y.I.product μ k ∈ Y.D.Γell → Y.I.product μ k ∈ Y.D.Γunip

/-- Restrict the coordinates in a single part to products, extending by zero
outside that part. The two injections preserve finite support. -/
def productCoordinates (q : A.ζ.Part S) : Y.D.U q →ₗ[ℂ]
    (A.D.Γ × A.Z.unramifiedClasses A.V S →₀ ℂ) :=
  (Finsupp.lcomapDomain _ Y.I.product_injective).comp
    ((Finsupp.lmapDomain ℂ ℂ (Sigma.mk q : Y.D.gamma q → Y.D.Γ)).comp
      (Y.D.A q).repr.toLinearMap)

variable {E : Type t} [AddCommGroup E] [Module ℂ E]

/-- Apply the unit or weighted orbital integral to the new factor and send the
old factor to `b μ`, typically a projected induced distribution. -/
def contract (q : A.ζ.Part S) (r : A.Z.unramifiedClasses A.V S → ℂ) (b : A.D.Γ → E) :
    Y.D.U q →ₗ[ℂ] E :=
  (Finsupp.linearCombination ℂ (fun x => r x.2 • b x.1)).comp (Y.productCoordinates q)

theorem contract_apply (q : A.ζ.Part S) (r : A.Z.unramifiedClasses A.V S → ℂ)
    (b : A.D.Γ → E) (d : Y.D.U q) :
    Y.contract q r b d = ∑ᶠ μ, ∑ᶠ k, (Y.productCoordinates q d (μ, k) * r k) • b μ := by
  let c := Y.productCoordinates q d
  let g := fun x : A.D.Γ × A.Z.unramifiedClasses A.V S => (c x * r x.2) • b x.1
  have hs : Function.support g ⊆ (c.support : Set _) := by
    intro x hx
    exact Finsupp.mem_support_iff.mpr fun he => hx (by simp [g, he])
  calc
    _ = ∑ x ∈ c.support, g x := by
      simp only [contract, LinearMap.comp_apply, Finsupp.linearCombination_apply,
        Finsupp.sum, g, c, mul_smul]
    _ = ∑ᶠ x, g x := (finsum_eq_sum_of_support_subset g hs).symm
    _ = _ := finsum_curry g (c.support.finite_toSet.subset hs)

private theorem productCoordinates_ellipticVector (q : A.ζ.Part S) (hq : A.ζ.IsUnipotentPart S q)
    (hC : Y.C.EllipticInputs) (hY : Y.IdentityProducts) (μ : A.D.Γ) (hμ : μ ∈ A.D.Γunip)
    (k : A.Z.unramifiedClasses A.V S) :
    Y.productCoordinates q (Y.C.ellipticVector q) (μ, k) = Y.C.aEll (Y.I.product μ k) := by
  change Finsupp.mapDomain (Sigma.mk q : Y.D.gamma q → Y.D.Γ)
    ((Y.D.A q).repr (Y.C.ellipticVector q)) (Y.I.product μ k) = _
  rw [CoefficientFamilies.ellipticVector, LinearEquiv.apply_symm_apply]
  generalize he : Y.I.product μ k = a
  by_cases ha : a.1 = q
  · obtain ⟨p, i⟩ := a
    change p = q at ha
    subst p
    exact Finsupp.mapDomain_apply_of_injective (fun _ _ h => Sigma.mk.inj h |>.2 |> eq_of_heq) _ i
  · rw [Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨i, rfl⟩; exact ha rfl)]
    symm
    by_contra hc
    have h := (hC.1 a hc).1
    rw [← he] at h ha
    exact ha (((Y.D.mem_Γunip_iff_part _).mp (hY μ hμ k h)).unique hq)

/-- The contraction at an identity part accounts for *all* the rows seen by `b`. -/
theorem contract_ellipticVector (q : A.ζ.Part S) (hq : A.ζ.IsUnipotentPart S q)
    (hC : Y.C.EllipticInputs) (hY : Y.IdentityProducts)
    (r : A.Z.unramifiedClasses A.V S → ℂ) (b : A.D.Γ → E)
    (hb : ∀ μ, b μ ≠ 0 → μ ∈ A.D.Γunip) :
    Y.contract q r b (Y.C.ellipticVector q) = ∑ᶠ μ, Y.row r μ • b μ := by
  rw [contract_apply]
  apply finsum_congr
  intro μ
  by_cases h : b μ = 0
  · simp [h]
  rw [row, finsum_mem_def, finsum_smul]
  apply finsum_congr
  intro k
  rw [Y.productCoordinates_ellipticVector q hq hC hY μ (hb μ h) k]
  by_cases hk : k ∈ Y.P.ellipticClasses
  · rw [Set.indicator_of_mem hk]
  · have hz : Y.C.aEll (Y.I.product μ k) = 0 := by
      by_contra hc
      refine hk ⟨μ, Y.I.product μ k, ?_, (hC.1 _ hc).1⟩
      rw [Y.I.pair_eq]
      simp
    simp [Set.indicator_of_notMem hk, hz]

end CoefficientCase.Enlargement

namespace CoefficientCase

omit [DecidableEq (Place F)]

/-- Ordinary basis vector restricted to the part `p`. -/
def projectΓ (A : CoefficientCase.{u,v,w,r} F) (p : A.ζ.Part A.V) (μ : A.D.Γ) : A.D.U p :=
  if h : μ.1 = p then A.D.A p (h ▸ μ.2) else 0

theorem projectΓ_same (p : A.ζ.Part A.V) (j : A.D.gamma p) :
    A.projectΓ p ⟨p, j⟩ = A.D.A p j := by simp [projectΓ]

theorem projectΓ_mem_unip (p : A.ζ.Part A.V) (hp : A.ζ.IsUnipotentPart A.V p)
    (μ : A.D.Γ) (h : A.projectΓ p μ ≠ 0) : μ ∈ A.D.Γunip := by
  rw [A.D.mem_Γunip_iff_part]
  by_cases he : μ.1 = p
  · exact he.symm ▸ hp
  · exact (h (dite_eq_right he)).elim

theorem finsum_projectΓ (p : A.ζ.Part A.V) (a : A.D.Γ → ℂ) :
    (∑ᶠ μ, a μ • A.projectΓ p μ) = ∑ᶠ j, a ⟨p, j⟩ • A.D.A p j := by
  let e : A.D.gamma p ↪ A.D.Γ := Function.Embedding.sigmaMk p
  calc
    _ = ∑ᶠ μ ∈ Set.range e, a μ • A.projectΓ p μ := by
      rw [finsum_mem_def]
      apply finsum_congr
      rintro ⟨q, j⟩
      by_cases h : q = p
      · subst q
        rw [Set.indicator_of_mem (show (⟨p, j⟩ : A.D.Γ) ∈ Set.range e from ⟨j, rfl⟩)]
      · have h' : (⟨q, j⟩ : A.D.Γ) ∉ Set.range e := by
          rintro ⟨i, hi⟩
          exact h (congrArg Sigma.fst hi.symm)
        rw [Set.indicator_of_notMem h']
        simp [projectΓ, h]
    _ = _ := by
      rw [finsum_mem_range e.injective]
      exact finsum_congr fun j => congrArg (a ⟨p, j⟩ • ·) (projectΓ_same p j)

end CoefficientCase

namespace OrbitalLevis.Level

variable {L : OrbitalLevis A} (X : L.Level S) (W : L.WeylOrders)

/-- Identity parts at the enlarged level, with the two support properties
used to project the ordinary formula onto the identity part at the old level. -/
structure IdentityParts (p : A.ζ.Part A.V) where
  full : A.ζ.Part S
  sub : ∀ i, (L.levi i).M.ζ.Part S
  full_unip : A.ζ.IsUnipotentPart S full
  sub_unip : ∀ i, (L.levi i).M.ζ.IsUnipotentPart S (sub i)
  full_products : X.full.IdentityProducts
  sub_products : ∀ i, (X.sub i).IdentityProducts
  induction : ∀ i μ, (L.levi i).indΓ μ p ≠ 0 → μ ∈ (L.levi i).M.D.Γunip

/-- The fixed-level coordinate calculation in the ordinary unipotent formula. -/
theorem ellipticVector_eq_block (hgen : InvariantGenerationStatement.{u,v,w,r})
    (hr : ∀ i, (L.levi i).RestrictionLaws)
    (hEll : X.full.EllipticInputs ∧ ∀ i, (X.sub i).EllipticInputs)
    (p : A.ζ.Part A.V) (hp : A.ζ.IsUnipotentPart A.V p)
    (hf : {j | (⟨p, j⟩ : A.D.Γ) ∈ L.Γ}.Finite)
    (hrow : ∀ γ ∈ A.D.Γunip, A.C.aEll γ = X.fullRow γ + X.properRow W γ) :
    A.C.ellipticVector p = X.block W p := by
  apply (A.D.A p).repr.injective
  rw [CoefficientFamilies.ellipticVector, LinearEquiv.apply_symm_apply]
  ext j
  rw [((hgen L W hr).1 X p hf hEll).2.2.2 j]
  exact hrow ⟨p, j⟩ ((A.D.mem_Γunip_iff_part _).mpr hp)

/-- Decomposition into contractions of the full group and its proper Levis. -/
theorem block_eq_contract (hEll : X.full.EllipticInputs ∧ ∀ i, (X.sub i).EllipticInputs)
    (p : A.ζ.Part A.V) (hp : A.ζ.IsUnipotentPart A.V p) (Q : X.IdentityParts p) :
    X.block W p =
      X.full.contract Q.full (X.full.P.unramifiedOrbital X.unit) (A.projectΓ p)
        (X.full.C.ellipticVector Q.full) +
      ∑ᶠ i, W.ratio i • (X.sub i).contract (Q.sub i) (X.r i)
        (fun μ => (L.levi i).indΓ μ p) ((X.sub i).C.ellipticVector (Q.sub i)) := by
  rw [block, X.full.contract_ellipticVector _ Q.full_unip hEll.1.1 Q.full_products _ _
    (A.projectΓ_mem_unip p hp), CoefficientCase.finsum_projectΓ]
  congr 1
  apply finsum_congr
  intro i
  rw [(X.sub i).contract_ellipticVector _ (Q.sub_unip i) (hEll.2 i).1 (Q.sub_products i)
    _ _ (Q.induction i)]
  rfl

end OrbitalLevis.Level

end Langlands.Stabilization.Geometric
