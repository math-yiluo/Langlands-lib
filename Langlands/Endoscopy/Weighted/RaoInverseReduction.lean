import Langlands.Endoscopy.Weighted.RaoInverse
import Langlands.Endoscopy.Weighted.RaoExponential
import Langlands.Endoscopy.Weighted.FilteredInverse
import Langlands.Endoscopy.Weighted.LeviLatticeActualProof
import Langlands.Endoscopy.Weighted.RadicalNormalizationReduction
import Langlands.GroupScheme.Rational.SubquotientSpectralIntegrality
import Langlands.GroupScheme.Lie.AdjointTangentBracket

/-! # Inverting the radical substitution from three inputs -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie Matrix
open scoped Langlands.Endoscopy.Weighted.RationalLie

namespace Langlands.Endoscopy.Weighted.Unramified
open LogGerm TorusCancellation

universe t

attribute [local instance] radicalTop

namespace RaoInverse

section WallAlgebra

variable {F : Type t} [Field F] {I : Type} [Fintype I] {V : Type} {n : ℕ} {β : Fin n → I → ℤ}

theorem character_mem (a : I → ℤ) :
    (fun (b : Torus F I) (_ : V → F) => (eval a b : F)) ∈ wallAlgebra F V β :=
  Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩)

theorem coord_mem (i : V) :
    (fun (_ : Torus F I) (z : V → F) => z i) ∈ wallAlgebra F V β :=
  Algebra.subset_adjoin (Or.inr (Or.inl ⟨i, rfl⟩))

theorem wallsInv_mem :
    (fun (b : Torus F I) (_ : V → F) => (walls β b)⁻¹) ∈ wallAlgebra F V β :=
  Algebra.subset_adjoin (Or.inr (Or.inr rfl))

theorem const_mem (c : F) :
    (fun (_ : Torus F I) (_ : V → F) => c) ∈ wallAlgebra F V β :=
  (wallAlgebra F V β).algebraMap_mem c

theorem eval_mem {σ : Type*} (g : σ → Torus F I → (V → F) → F)
    (hg : ∀ s, g s ∈ wallAlgebra F V β) (p : MvPolynomial σ F) :
    (fun b z => MvPolynomial.eval (fun s => g s b z) p) ∈ wallAlgebra F V β := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using const_mem (I := I) (V := V) (β := β) a
  | add p q hp hq =>
    convert add_mem hp hq using 1
    funext b z
    simp
  | mul_X p s hp =>
    convert mul_mem hp (hg s) using 1
    funext b z
    simp

theorem linear_mulVec_mem {m : Type*} [Fintype m] [DecidableEq m]
    (φ : (m → F) →ₗ[F] F) (v : m → F) (N : Torus F I → (V → F) → Matrix m m F)
    (hN : ∀ k l, (fun b z => N b z k l) ∈ wallAlgebra F V β) :
    (fun b z => φ (N b z *ᵥ v)) ∈ wallAlgebra F V β := by
  have h : (fun b z => φ (N b z *ᵥ v)) =
      ∑ k, ∑ l, (v l * φ (fun j => if k = j then 1 else 0)) • (fun b z => N b z k l) := by
    funext b z
    rw [LinearMap.pi_apply_eq_sum_univ φ]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [h]
  exact Subalgebra.sum_mem _ fun k _ => Subalgebra.sum_mem _ fun l _ =>
    Subalgebra.smul_mem _ (hN k l) _

end WallAlgebra

section Positions

variable {F : Type t} [Field F] {I : Type} [Fintype I]

theorem eval_neg_eq (α : I → ℤ) (b : Torus F I) : eval (-α) b = (eval α b)⁻¹ := by
  simp [LogGerm.eval, zpow_neg, Finset.prod_inv_distrib]

theorem eval_ne_one {S : Finset (I → ℤ)} {α : I → ℤ} (hα : α ∈ S ∨ -α ∈ S) {b : Torus F I}
    (hb : b ∈ positions F S) : (eval α b : F) ≠ 1 := by
  intro hi
  have he : eval α b = 1 := Units.ext hi
  rcases hα with h | h
  · exact hb _ h he
  · apply hb _ h
    rw [eval_neg_eq, he, inv_one]

end Positions

theorem radicalSpace_le_weightsFrom {F : Type t} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    [IsAffineHom (Dynamic.Affine.unipotentScheme χ).X.hom] :
    radicalSpace χ ≤ RationalLie.weightsFrom χ 1 := by
  rw [radicalSpace, LeviLatticeActual.range_unipotentHom]
  refine iSup_le fun m => ?_
  unfold RationalLie.weightsFrom
  exact le_iSup₂_of_le ((m : ℤ) + 1) (by omega) le_rfl

section Orbit

variable {I : Type} [Fintype I] {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {S : Finset (I → ℤ)} (R : RadicalOrbit F S)

theorem walls_ne_zero {b : Torus F I} (hb : b ∈ positions F S) : walls R.root b ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (eval_ne_one (R.allowed j) hb)

theorem root_ne_zero (hd : Dense (positions F S)) (j : Fin R.n) : R.root j ≠ 0 := by
  intro h
  have h0 : (0 : I → ℤ) ∈ S := by
    rcases R.allowed j with h' | h'
    · rwa [h] at h'
    · rwa [h, neg_zero] at h'
  obtain ⟨b, hb⟩ := hd.nonempty
  exact hb 0 h0 (by simp [LogGerm.eval])

/-- The matrix of the torus action in the radical basis. -/
def torusMatrix (b : Torus F I) : Matrix (Fin R.n) (Fin R.n) F :=
  Matrix.diagonal fun j => (eval (R.root j) b : F)

theorem toMatrix_T (b : Torus F I) :
    LinearMap.toMatrix R.basis R.basis (R.T b).toLinearMap = torusMatrix R b := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [LinearMap.toMatrix_apply, R.action, torusMatrix]
  · simp [LinearMap.toMatrix_apply, R.action, torusMatrix, hij]

theorem commute_T {ξ : RationalPoint.levi R.χ} (hc : ∀ b, Commute (R.a b) ξ)
    (U : Module.End F (radicalSpace R.χ))
    (hu : ∀ v, (U v : RationalLie.Space R.G) =
      (ξ : rationalPoints R.G)⁻¹ • (v : RationalLie.Space R.G)) (b : Torus F I) :
    Commute U (R.T b).toLinearMap := by
  refine LinearMap.ext fun v => Subtype.ext ?_
  change (U (R.T b v) : RationalLie.Space R.G) = (R.T b (U v) : RationalLie.Space R.G)
  rw [hu, R.inverse, R.inverse, hu, smul_smul, smul_smul, ← mul_inv_rev, ← mul_inv_rev]
  have he : (R.a b : rationalPoints R.G) * ξ = ξ * R.a b := congrArg Subtype.val (hc b).eq
  rw [he]

theorem mulVec_equivFun (b : Torus F I) (U : Module.End F (radicalSpace R.χ))
    (w : radicalSpace R.χ) :
    (LinearMap.toMatrix R.basis R.basis U * torusMatrix R b) *ᵥ R.basis.equivFun w =
      R.basis.equivFun (U (R.T b w)) := by
  rw [← toMatrix_T R b, ← LinearMap.toMatrix_mul]
  simp only [Module.Basis.equivFun_apply]
  have h := LinearMap.toMatrix_mulVec_repr R.basis R.basis (U * (R.T b).toLinearMap) w
  rw [Module.End.mul_apply, LinearEquiv.coe_coe] at h
  exact h

theorem endo_eq {ξ : RationalPoint.levi R.χ} (b : Torus F I)
    (U : Module.End F (radicalSpace R.χ))
    (hu : ∀ v, (U v : RationalLie.Space R.G) =
      (ξ : rationalPoints R.G)⁻¹ • (v : RationalLie.Space R.G))
    (A : Module.End F (Fin R.n → F))
    (hA : ∀ x, (R.basis.equivFun.symm (A x) : RationalLie.Space R.G) =
      ((R.a b * ξ : RationalPoint.levi R.χ) : rationalPoints R.G)⁻¹ •
        (R.basis.equivFun.symm x : RationalLie.Space R.G))
    (x : Fin R.n → F) :
    A x = (LinearMap.toMatrix R.basis R.basis U * torusMatrix R b) *ᵥ x := by
  obtain ⟨w, rfl⟩ := R.basis.equivFun.surjective x
  rw [mulVec_equivFun R b U w]
  apply R.basis.equivFun.symm.injective
  apply Subtype.val_injective
  rw [hA, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, hu, R.inverse, smul_smul,
    Subgroup.coe_mul, mul_inv_rev]

set_option synthInstance.maxHeartbeats 400000 in
theorem det_eq {ξ : RationalPoint.levi R.χ} (hc : ∀ b, Commute (R.a b) ξ)
    (U : Module.End F (radicalSpace R.χ)) (hU : IsNilpotent (U - 1))
    (hu : ∀ v, (U v : RationalLie.Space R.G) =
      (ξ : rationalPoints R.G)⁻¹ • (v : RationalLie.Space R.G))
    {b : Torus F I} (hb : b ∈ positions F S) :
    (1 - LinearMap.toMatrix R.basis R.basis U * torusMatrix R b).det =
      (-1) ^ R.n * walls R.root b := by
  have : FiniteDimensional F (radicalSpace R.χ) := Module.Finite.of_basis R.basis
  have hD : (1 - torusMatrix R b).det = (-1) ^ R.n * walls R.root b := by
    have hm : (1 : Matrix (Fin R.n) (Fin R.n) F) - torusMatrix R b =
        Matrix.diagonal fun j => -wall (R.root j) b := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [torusMatrix, wall]
      · simp [torusMatrix, hij, Matrix.one_apply_ne hij]
    rw [hm, Matrix.det_diagonal, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
    rfl
  have hsub : ∀ X : Module.End F (radicalSpace R.χ),
      LinearMap.toMatrix R.basis R.basis (1 - X) = 1 - LinearMap.toMatrix R.basis R.basis X := by
    intro X
    have h := map_sub (LinearMap.toMatrix R.basis R.basis) 1 X
    rw [LinearMap.toMatrix_one] at h
    exact h
  have hT : LinearMap.det (1 - (R.T b).toLinearMap) = (1 - torusMatrix R b).det := by
    rw [← LinearMap.det_toMatrix R.basis, hsub, toMatrix_T]
  have hne : LinearMap.det (1 - (R.T b).toLinearMap) ≠ 0 := by
    rw [hT, hD]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (walls_ne_zero R hb)
  have h := RadicalNormalization.det_one_sub_mul _ U (commute_T R hc U hu b) hU hne
  rw [← hD, ← hT, ← h, ← LinearMap.det_toMatrix R.basis, hsub, LinearMap.toMatrix_mul,
    toMatrix_T]

theorem exists_coord : ∃ coord : RationalLie.Space R.G →ₗ[F] (Fin R.n → F),
    ∀ w : radicalSpace R.χ, coord w = R.basis.equivFun w := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (radicalSpace R.χ).subtype
    (Submodule.ker_subtype _)
  refine ⟨R.basis.equivFun.toLinearMap ∘ₗ g, fun w => ?_⟩
  show R.basis.equivFun (g ((radicalSpace R.χ).subtype w)) = _
  rw [← LinearMap.comp_apply g, hg, LinearMap.id_apply]

end Orbit

set_option maxRecDepth 4096 in
/-- The inverse of the radical substitution, from the uniform filtered inverse,
the wall polynomial bounds and the exponential coordinates. -/
theorem raoInverse_of (hF : FilteredInverseStatement.{t})
    (hW : TorusCancellation.WallPolynomialStatement.{t})
    (hE : RaoExponentialStatement.{t}) : RaoInverseStatement.{t} := by
  intro F _ _ _ _ _ I _ S R _ hdense E hFE G₀ _ _ _ χ α _ i hinj hrange k E₀ ζ hE₀ hζ hcomp β _
  classical
  dsimp only [RadicalOrbit.FilteredExp] at hFE
  obtain ⟨hlie, hneg, ⟨p, hp⟩, d, hd⟩ := hFE
  obtain ⟨q, hq⟩ := hF F R.n d p
  have hcomp' : ∀ x, (∀ b, Commute (R.a b) (ζ x)) ∧ ∃ U : Module.End F (radicalSpace R.χ),
      IsNilpotent (U - 1) ∧ ∀ v, (U v : RationalLie.Space R.G) =
        (ζ x : rationalPoints R.G)⁻¹ • (v : RationalLie.Space R.G) := hcomp
  choose hc U hU hu using hcomp'
  let A : Torus F I → (α → F) → Matrix (Fin R.n) (Fin R.n) F := fun b x =>
    LinearMap.toMatrix R.basis R.basis (U x) * torusMatrix R b
  let xz : ((α ⊕ β) ⊕ Fin R.n → F) → α → F := fun z a => z (Sum.inl (Sum.inl a))
  let c : F := (-1) ^ R.n
  let g : ((Fin R.n × Fin R.n) ⊕ Unit) ⊕ Fin R.n → Torus F I →
      ((α ⊕ β) ⊕ Fin R.n → F) → F :=
    Sum.elim (Sum.elim (fun al b z => A b (xz z) al.1 al.2)
      (fun _ b _ => c * (walls R.root b)⁻¹)) (fun j _ z => z (Sum.inr j))
  let y : Torus F I → ((α ⊕ β) ⊕ Fin R.n → F) → Fin R.n → F := fun b z j =>
    MvPolynomial.eval (fun s => g s b z) (q j)
  -- The entries of the unipotent factor are polynomial in the Levi coordinates.
  have hUmem : ∀ a l, (fun (_ : Torus F I) (z : (α ⊕ β) ⊕ Fin R.n → F) =>
      LinearMap.toMatrix R.basis R.basis (U (xz z)) a l) ∈ wallAlgebra F _ R.root := by
    obtain ⟨E', -, hE'iff, -, hE'neg, -, -, -, hE'poly⟩ := hE χ i hinj hrange
    have hE₀eq : ∀ x, E₀ x = E' x := fun x => ((hE'iff x (E₀ x)).1 (hE₀ x)).symm
    let cR := Lie.finiteCoordinates R.G
    let e := Lie.coordinateEquiv cR F
    let ρ := Lie.adjointRepresentation cR
    obtain ⟨-, P₀, hP₀⟩ := hE'poly _ (ρ.restrict k)
    obtain ⟨coord, hcoord⟩ := exists_coord R
    have key : ∀ (h : rationalPoints R.G) (Y : RationalLie.Space R.G),
        (ρ.rationalMatrix h : Matrix _ _ F) *ᵥ e Y = e (h • Y) := by
      intro h Y
      rw [MatrixRepresentation.rationalMatrix_eq_affineMatrix]
      exact Lie.adjointRepresentation_affineAction cR (CommAlgCat.of (CommRingCat.of F) F)
        (AffineWeil.sectionsCoeffEquiv F R.G h) Y
    have hinv : ∀ x, (ζ x : rationalPoints R.G)⁻¹ = rationalPoints.map k (E' (-x)) := by
      intro x
      rw [hζ, hE₀eq, hE'neg, map_inv]
    have hentry : ∀ x a l, LinearMap.toMatrix R.basis R.basis (U x) a l =
        (LinearMap.proj a ∘ₗ coord ∘ₗ e.symm.toLinearMap)
          (((ρ.restrict k).rationalMatrix (E' (-x)) : Matrix _ _ F) *ᵥ
            e (R.basis l : RationalLie.Space R.G)) := by
      intro x a l
      rw [LinearMap.toMatrix_apply, MatrixRepresentation.rationalMatrix_restrict,
        ← rationalPoints.map_apply, key, ← hinv, ← hu x]
      simp [hcoord]
    intro a l
    have h1 : (fun (_ : Torus F I) (z : (α ⊕ β) ⊕ Fin R.n → F) =>
        LinearMap.toMatrix R.basis R.basis (U (xz z)) a l) =
        fun _ z => (LinearMap.proj a ∘ₗ coord ∘ₗ e.symm.toLinearMap)
          (((ρ.restrict k).rationalMatrix (E' (-(xz z))) : Matrix _ _ F) *ᵥ
            e (R.basis l : RationalLie.Space R.G)) := by
      funext _ z
      exact hentry _ a l
    rw [h1]
    refine linear_mulVec_mem _ _ _ fun a' l' => ?_
    have h2 : (fun (_ : Torus F I) (z : (α ⊕ β) ⊕ Fin R.n → F) =>
        ((ρ.restrict k).rationalMatrix (E' (-(xz z))) : Matrix _ _ F) a' l') =
        fun b z => MvPolynomial.eval (fun s => (fun (_ : Torus F I)
          (z : (α ⊕ β) ⊕ Fin R.n → F) => -(z (Sum.inl (Sum.inl s)))) b z) (P₀ a' l') := by
      funext _ z
      rw [hP₀]
      rfl
    rw [h2]
    exact eval_mem _ (fun s => neg_mem (coord_mem _)) _
  have hgmem : ∀ s, g s ∈ wallAlgebra F _ R.root := by
    rintro ((⟨a, l⟩ | _) | j)
    · have h1 : (fun b' z => A b' (xz z) a l) =
          (fun _ z => LinearMap.toMatrix R.basis R.basis (U (xz z)) a l) *
            (fun b' (_ : (α ⊕ β) ⊕ Fin R.n → F) => (eval (R.root l) b' : F)) := by
        funext b' z
        simp [A, torusMatrix, Matrix.mul_diagonal]
      change (fun b' z => A b' (xz z) a l) ∈ _
      rw [h1]
      exact mul_mem (hUmem a l) (character_mem _)
    · exact mul_mem (const_mem c) wallsInv_mem
    · exact coord_mem _
  have hy : ∀ j, (fun b z => y b z j) ∈ wallAlgebra F _ R.root := fun j =>
    eval_mem g hgmem (q j)
  refine ⟨y, hy, ?_, ?_⟩
  · intro b hb x u n
    obtain ⟨Ag, W, hv, hEA, hW0, hWd, hWanti, hWmap, hWcong⟩ := hd (R.a b * ζ x)
    have hAg : ∀ s, Ag s = A b x *ᵥ s := fun s => endo_eq R b (U x) (hu x) Ag hv s
    have hdet : (1 - A b x).det = c * walls R.root b := det_eq R (hc x) (U x) (hU x) (hu x) hb
    have hc0 : c ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    have hcw : c * (walls R.root b)⁻¹ = (1 - A b x).det⁻¹ := by
      rw [hdet, mul_inv, show c⁻¹ = c by rw [← inv_pow, inv_neg, inv_one]]
    have hΔ : ∀ w, (fun j => MvPolynomial.eval (Sum.elim (-(A b x *ᵥ w)) w) (p j)) =
        E.symm (E (-(A b x *ᵥ w)) * E w) := fun w => funext fun j => (hp _ _ j).symm
    obtain ⟨hleft, -⟩ := hq (A b x)
      (by rw [hdet]; exact mul_ne_zero hc0 (walls_ne_zero R hb)) W hW0 hWd hWanti
      (by
        intro j s hs
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← hAg]
        have h' := Submodule.mem_map_of_mem (f := Ag) hs
        rw [hWmap j] at h'
        exact sub_mem hs h')
      (by
        intro j v s hs
        beta_reduce
        rw [hΔ, hΔ]
        have hAs : A b x *ᵥ s ∈ W j := by
          rw [← hAg]
          have h' := Submodule.mem_map_of_mem (f := Ag) hs
          rwa [hWmap j] at h'
        have h1 := hWcong j (-(A b x *ᵥ v)) v (-(A b x *ᵥ s)) s (neg_mem hAs) hs
        rw [Matrix.mulVec_add, neg_add, Matrix.sub_mulVec, Matrix.one_mulVec,
          show s - A b x *ᵥ s = -(A b x *ᵥ s) + s by abel]
        exact h1)
    have hn : E.symm (radicalChange R.χ (R.a b * ζ x) n) =
        (fun j => MvPolynomial.eval (Sum.elim (-(A b x *ᵥ E.symm n)) (E.symm n)) (p j)) := by
      rw [hΔ]
      congr 1
      rw [radicalChange, ← hAg, hneg, hEA, E.apply_symm_apply]
    have hgz : ∀ w, (fun s => g s b (Sum.elim (Sum.elim x u) w)) =
        Sum.elim (Sum.elim (Function.uncurry (A b x)) (fun _ : Unit => (1 - A b x).det⁻¹)) w := by
      intro w
      funext s
      rcases s with ((⟨a, l⟩ | _) | j)
      · rfl
      · exact hcw
      · rfl
    show E (fun j => MvPolynomial.eval
      (fun s => g s b (Sum.elim (Sum.elim x u) (E.symm (radicalChange R.χ (R.a b * ζ x) n))))
        (q j)) = n
    rw [hgz, hn]
    exact (congrArg E (hleft (E.symm n))).trans (E.apply_symm_apply n)
  · intro Λ κ _ _ r hr
    let vlin : (Fin R.n → F) →ₗ[F] RationalLie.Space R.G :=
      (radicalSpace R.χ).subtype ∘ₗ R.basis.equivFun.symm.toLinearMap
    have hvinj : Function.Injective vlin :=
      (Submodule.injective_subtype _).comp R.basis.equivFun.symm.injective
    have hvrange : LinearMap.range vlin ≤ RationalLie.weightsFrom R.χ 1 := by
      rintro _ ⟨w, rfl⟩
      exact radicalSpace_le_weightsFrom R.χ (R.basis.equivFun.symm w).2
    obtain ⟨E'', -, hE''iff, -, -, -, -, -, hE''poly⟩ := hE R.χ vlin hvinj hvrange
    have hE''eq : ∀ w, E'' w = (E w : rationalPoints R.G) := fun w =>
      (hE''iff w _).1 (hlie w)
    choose m ρ v φ hφ using hr
    have hpoly : ∀ ω, ∃ P : Matrix (Fin (m ω)) (Fin (m ω)) (MvPolynomial (Fin R.n) F),
        ∀ w a l, (ρ ω).rationalMatrix (E'' w) a l = MvPolynomial.eval w (P a l) :=
      fun ω => (hE''poly (m ω) (ρ ω)).2
    choose P hP using hpoly
    let f : Λ → κ → Torus F I → ((α ⊕ β) ⊕ Fin R.n → F) → F :=
      fun ω j b z => r ω (E (y b z)).val⁻¹ j
    have hf : ∀ ω j, f ω j ∈ wallAlgebra F _ R.root := by
      intro ω j
      have h1 : f ω j = fun b z => (LinearMap.proj j ∘ₗ φ ω)
          (((ρ ω).rationalMatrix (E'' (-(y b z))) : Matrix _ _ F) *ᵥ v ω) := by
        funext b z
        simp only [f, LinearMap.comp_apply, LinearMap.proj_apply]
        rw [hφ, hE''eq, hneg]
        rfl
      rw [h1]
      refine linear_mulVec_mem _ _ _ fun a l => ?_
      have h2 : (fun b z => ((ρ ω).rationalMatrix (E'' (-(y b z))) : Matrix _ _ F) a l) =
          fun b z => MvPolynomial.eval (fun s => (fun b z => -(y b z s)) b z) (P ω a l) := by
        funext b z
        rw [hP]
        rfl
      rw [h2]
      exact eval_mem _ (fun s => neg_mem (hy s)) _
    obtain ⟨D, hD⟩ := hW F I _ Λ κ (positions F S) R.n R.root (root_ne_zero R hdense)
      (fun b hb => walls_ne_zero R hb) f hf
    exact ⟨D, fun ω => ⟨(hD ω).1, fun b => continuous_pi fun j => (hD ω).2 j b⟩⟩

end RaoInverse

end Langlands.Endoscopy.Weighted.Unramified
