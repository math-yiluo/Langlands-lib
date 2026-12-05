import Langlands.Shimura.LevelRelativeCohomologyColimit
import Langlands.Shimura.SmallLevelTowerEquiv

/-! # Towers whose levels are relative cohomology of fixed vectors

Let `σ` be an algebra with involution whose sufficiently small levels exist, `Φ` a functor from
these levels to the compact open levels of `G(A_f)` sending a transporter to its inverse
ordinary element and such that every open subgroup of `G(A_f)` contains `Φ(U)` for some
sufficiently small `U`, and, for each `χ` in an index type `X`, `σG χ` a smooth representation of
`G(A_f)` on `W χ` commuting with an action of a Harish-Chandra pair `(𝔤, K)` with `𝔤`
finite-dimensional, and `E χ` a module over the pair. If a presheaf `H` of `k`-modules satisfies
`ℂ ⊗_k H(U) ≅ ⨁_χ H^q(𝔤, K; W_χ^{Φ(U)} ⊗ E_χ)` naturally in `U`, then for every finite `I` for
which the presheaf `U ↦ ℂ ⊗_k (I → H(U))` is level-trivial, its tower is isomorphic, as a
representation of `G(A_f)`, to `⨁_{(j, χ) ∈ I × X} H^q(𝔤, K; W_χ ⊗ E_χ)`
(`nonempty_levelCohomologyDirectSum_towerEquiv`). See `SmallLevelRelativeCohomologyTower.md`.
-/

noncomputable section

open CategoryTheory Opposite
open scoped DirectSum

set_option autoImplicit false

namespace Langlands.Shimura.SmallLevelGaloisTower

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair LevelHecke
open CompactOpenLevel RestrictedLevelColimit

attribute [local instance 100] LieRing.ofAssociativeRing

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] {σ : AlgebraInvolution ℚ B}
  (Φ : σ.SmallLevelCategory ⥤ CompactOpenLevel σ.FiniteAdelicPoints)
  {X K L : Type} [Group K] [LieRing L] [LieAlgebra ℂ L]
  {W E : X → Type} [∀ χ, AddCommGroup (W χ)] [∀ χ, Module ℂ (W χ)]
  [∀ χ, AddCommGroup (E χ)] [∀ χ, Module ℂ (E χ)]
  (σG : ∀ χ, Representation ℂ σ.FiniteAdelicPoints (W χ))
  (σK : ∀ χ, Representation ℂ K (W χ)) (σL : ∀ χ, L →ₗ⁅ℂ⁆ Module.End ℂ (W χ))
  (hK : ∀ χ g k, σG χ g * σK χ k = σK χ k * σG χ g)
  (hL : ∀ χ g x, σG χ g * σL χ x = σL χ x * σG χ g)
  (P : HarishChandraPair K L) (ξK : ∀ χ, Representation ℂ K (E χ))
  (ξL : ∀ χ, L →ₗ⁅ℂ⁆ Module.End ℂ (E χ)) (q : ℕ)

/-- The presheaf `U ↦ ⨁_χ H^q(𝔤, K; W_χ^{Φ(U)} ⊗ E_χ)` on the sufficiently small levels. -/
abbrev levelCohomologyDirectSum : σ.SmallLevelCategoryᵒᵖ ⥤ ModuleCat.{0} ℂ :=
  directSumPresheaf fun χ => Φ.op ⋙ levelTensorCohomologyPresheaf (σG := σG χ) (σK χ) (σL χ)
    (hK χ) (hL χ) P (ξK χ) (ξL χ) q

/-- The map `⨁_χ H^q(𝔤, K; W_χ^{Φ(U)} ⊗ E_χ) → ⨁_χ H^q(𝔤, K; W_χ ⊗ E_χ)` induced in each summand
by the inclusion of fixed vectors. -/
def levelCohomologyDirectSumLeg (U : σ.SmallLevelCategory) :
    (levelCohomologyDirectSum Φ σG σK σL hK hL P ξK ξL q).obj (op U) →ₗ[ℂ]
      ⨁ χ, P.tensorCohomology (σK χ) (σL χ) (ξK χ) (ξL χ) q :=
  DirectSum.lmap fun χ => levelCohomologyLeg (σG := σG χ) (σK χ) (σL χ) (hK χ) (hL χ) P (ξK χ)
    (ξL χ) q (Φ.obj U)

omit [Module.Finite ℚ B] in
/-- If `Φ` sends a transporter to its inverse ordinary element, the maps
`levelCohomologyDirectSumLeg` transform under a transporter `b` by the action of
`(unop b.element)⁻¹` on each summand. -/
theorem levelCohomologyDirectSumLeg_map
    (hΦ : ∀ {U V : σ.SmallLevelCategory} (b : V ⟶ U),
      (Φ.map b).element = (MulOpposite.unop b.hom.element)⁻¹)
    {U V : σ.SmallLevelCategory} (b : V ⟶ U)
    (x : (levelCohomologyDirectSum Φ σG σK σL hK hL P ξK ξL q).obj (op U)) :
    levelCohomologyDirectSumLeg Φ σG σK σL hK hL P ξK ξL q V
        (((levelCohomologyDirectSum Φ σG σK σL hK hL P ξK ξL q).map b.op).hom x) =
      Representation.directSum (fun χ => P.tensorCohomologyRepresentation (σK χ) (σL χ) (σG χ)
          (hK χ) (hL χ) (ξK χ) (ξL χ) q)
        (MulOpposite.unop b.hom.element)⁻¹
        (levelCohomologyDirectSumLeg Φ σG σK σL hK hL P ξK ξL q U x) := by
  let x' : ⨁ χ, (levelTensorCohomologyPresheaf (σG := σG χ) (σK χ) (σL χ) (hK χ) (hL χ) P
    (ξK χ) (ξL χ) q).obj (op (Φ.obj U)) := x
  rw [Representation.directSum_apply]
  apply DirectSum.ext
  intro χ
  have h := levelCohomologyLeg_map (σG := σG χ) (σK χ) (σL χ) (hK χ) (hL χ) P (ξK χ) (ξL χ) q
    (Φ.map b) (x' χ)
  rw [hΦ b] at h
  exact h

/-- For smooth representations the maps `levelCohomologyDirectSumLeg` are injective. -/
theorem levelCohomologyDirectSumLeg_injective (hσ : ∀ χ, IsSmooth (σG χ))
    (U : σ.SmallLevelCategory) :
    Function.Injective (levelCohomologyDirectSumLeg Φ σG σK σL hK hL P ξK ξL q U) :=
  (DirectSum.lmap_injective _).mpr fun χ => levelCohomologyLeg_injective (σG := σG χ) (σK χ)
    (σL χ) (hK χ) (hL χ) P (ξK χ) (ξL χ) q (hσ χ) (Φ.obj U)

omit [Module.Finite ℚ B] in
/-- If every `σG χ` is smooth, `𝔤` is finite-dimensional and every open subgroup contains some
`Φ(U)`, every vector of a single summand `H^q(𝔤, K; W_χ ⊗ E_χ)` is the image of some level. -/
theorem exists_levelCohomologyDirectSumLeg_eq_lof [Module.Finite ℂ L] [DecidableEq X]
    (hΦO : ∀ O : OpenSubgroup σ.FiniteAdelicPoints, ∃ U : σ.SmallLevelCategory,
      (Φ.obj U).subgroup ≤ O.toSubgroup)
    (hσ : ∀ χ, IsSmooth (σG χ)) (χ : X)
    (c : P.tensorCohomology (σK χ) (σL χ) (ξK χ) (ξL χ) q) :
    ∃ (U : σ.SmallLevelCategory) (y : (levelCohomologyDirectSum Φ σG σK σL hK hL P ξK ξL q).obj
        (op U)),
      levelCohomologyDirectSumLeg Φ σG σK σL hK hL P ξK ξL q U y =
        DirectSum.lof ℂ X (fun χ => P.tensorCohomology (σK χ) (σL χ) (ξK χ) (ξL χ) q) χ c := by
  obtain ⟨O, hO⟩ := exists_levelCohomologyLeg_eq (σG := σG χ) (σK χ) (σL χ) (hK χ) (hL χ) P
    (ξK χ) (ξL χ) q (hσ χ) c
  obtain ⟨U, hU⟩ := hΦO O
  obtain ⟨y, hy⟩ := hO (Φ.obj U) hU
  refine ⟨U, DirectSum.lof ℂ X (fun χ => (levelTensorCohomologyPresheaf (σG := σG χ) (σK χ)
    (σL χ) (hK χ) (hL χ) P (ξK χ) (ξL χ) q).obj (op (Φ.obj U))) χ y, ?_⟩
  subst hy
  exact DirectSum.lmap_lof (R := ℂ) (fun χ => levelCohomologyLeg (σG := σG χ) (σK χ) (σL χ)
    (hK χ) (hL χ) P (ξK χ) (ξL χ) q (Φ.obj U)) χ y

/-- **Towers of relative cohomology of fixed vectors.** Assume that sufficiently small levels
exist. Let `Φ` send each transporter to its inverse ordinary element, with every open subgroup
of `G(A_f)` containing some `Φ(U)`, let the representations `σG χ` be smooth and `𝔤`
finite-dimensional, and let `Θ : ℂ ⊗_k H ≅ (U ↦ ⨁_χ H^q(𝔤, K; W_χ^{Φ(U)} ⊗ E_χ))` be an
isomorphism of presheaves. Then for every finite `I` for which the presheaf
`complexPiPresheaf H I : U ↦ ℂ ⊗_k (I → H(U))` is level-trivial (`hF`), its tower is isomorphic,
as a representation of `G(A_f)`, to `⨁_{(j, χ) ∈ I × X} H^q(𝔤, K; W_χ ⊗ E_χ)`. -/
theorem nonempty_levelCohomologyDirectSum_towerEquiv [Nonempty σ.SmallLevelCategory]
    [Module.Finite ℂ L] {k : Type} [Field k] [Algebra k ℂ]
    (Hb : σ.SmallLevelCategoryᵒᵖ ⥤ ModuleCat.{0} k)
    (Θ : Hb ⋙ extensionUsingAlgebra (inferInstance : Algebra k ℂ) ≅
      levelCohomologyDirectSum Φ σG σK σL hK hL P ξK ξL q)
    (hΦ : ∀ {U V : σ.SmallLevelCategory} (b : V ⟶ U),
      (Φ.map b).element = (MulOpposite.unop b.hom.element)⁻¹)
    (hΦO : ∀ O : OpenSubgroup σ.FiniteAdelicPoints, ∃ U : σ.SmallLevelCategory,
      (Φ.obj U).subgroup ≤ O.toSubgroup)
    (hσ : ∀ χ, IsSmooth (σG χ)) (I : Type) [Finite I]
    (hF : IsLevelTrivial (complexPiPresheaf Hb I)) :
    Nonempty ((towerAction (complexPiPresheaf Hb I) hF).V.representation.Equiv
      (Representation.directSum fun p : I × X => P.tensorCohomologyRepresentation (σK p.2)
        (σL p.2) (σG p.2) (hK p.2) (hL p.2) (ξK p.2) (ξL p.2) q)) := by
  classical
  exact nonempty_complexPiPresheaf_towerEquiv Hb Θ
    (N := fun χ => P.tensorCohomology (σK χ) (σL χ) (ξK χ) (ξL χ) q)
    (fun χ => P.tensorCohomologyRepresentation (σK χ) (σL χ) (σG χ) (hK χ) (hL χ) (ξK χ) (ξL χ) q)
    (levelCohomologyDirectSumLeg Φ σG σK σL hK hL P ξK ξL q)
    (levelCohomologyDirectSumLeg_map Φ σG σK σL hK hL P ξK ξL q hΦ) I hF
    (levelCohomologyDirectSumLeg_injective Φ σG σK σL hK hL P ξK ξL q hσ)
    (exists_levelCohomologyDirectSumLeg_eq_lof Φ σG σK σL hK hL P ξK ξL q hΦO hσ)

end Langlands.Shimura.SmallLevelGaloisTower
