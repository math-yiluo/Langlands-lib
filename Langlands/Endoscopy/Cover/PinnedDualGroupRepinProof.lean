import Langlands.Endoscopy.Cover.PinnedDualGroupRepin
import Langlands.Endoscopy.Cover.PinnedDualGroupRootsForward
import Langlands.Stabilization.Elliptic.QuasiSplitRealization.PolynomialCurve
import Langlands.GroupScheme.Reductive.SplitRootLieLineProof

/-! # Repinning a pinned complex dual group along a splitting of its torus (proof)

This file proves `PinnedDualGroup.RepinStatement` as `PinnedDualGroup.repin`. The new pinned
dual group keeps the group, the matrix representation and the maximal torus of `D`; its root
datum is `D.datum` followed by `e`, its base is `b'` carried back along this equivalence, and the
trivialization of the Lie line of each simple root sends `1` to the differential of the given
root homomorphism. A root homomorphism is a polynomial one-parameter subgroup of `GL_n(ℂ)`
(`PinnedDualGroup.exists_lieVector_of_isDualRootHom`), and two such subgroups with the same
velocity are equal (`Repin.eq_of_velocity_eq`), so the normalized root map of the new pinning
gives back the given root homomorphism (`PinnedDualGroup.rootEmbedding_eq_of_velocity`).
-/

noncomputable section

open Multiplicative Polynomial
open scoped Matrix

namespace Langlands.Endoscopy.Cover

namespace Repin

open Langlands.Stabilization.Elliptic.DualModelConstruction

variable {m : Type} [Fintype m] [DecidableEq m]

/-- A polynomial one-parameter subgroup solves `u' = V u`, with `V` its velocity, as a matrix of
polynomials. -/
theorem derivative_mat {u : ℂ → GL m ℂ} (hu : PolyCurve u) (i k : m) :
    derivative (hu.mat i k) = ∑ e, C (hu.velocity i e) * hu.mat e k := by
  apply Polynomial.funext
  intro r
  rw [← taylor_coeff_one]
  have ht : taylor r (hu.mat i k) = ∑ e, hu.mat i e * C ((u r).val e k) := by
    apply Polynomial.funext
    intro s
    rw [taylor_eval, hu.mat_eval_apply, hu.add, Units.val_mul, Matrix.mul_apply,
      eval_finsetSum]
    simp [hu.mat_eval_apply]
  rw [ht, finsetSum_coeff, eval_finsetSum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [coeff_mul_C, eval_mul, eval_C, hu.mat_eval_apply]
  rfl

/-- Two polynomial one-parameter subgroups of `GL_m(ℂ)` with the same velocity are equal. -/
theorem eq_of_velocity_eq {u v : ℂ → GL m ℂ} (hu : PolyCurve u) (hv : PolyCurve v)
    (h : hu.velocity = hv.velocity) : u = v := by
  have hcoeff : ∀ n i k, (hu.mat i k).coeff n = (hv.mat i k).coeff n := by
    intro n
    induction n with
    | zero =>
      intro i k
      rw [coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, hu.mat_eval_apply,
        hv.mat_eval_apply, hu.zero, hv.zero]
    | succ n ih =>
      intro i k
      have hd : (derivative (hu.mat i k)).coeff n = (derivative (hv.mat i k)).coeff n := by
        rw [derivative_mat hu, derivative_mat hv, finsetSum_coeff, finsetSum_coeff]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [coeff_C_mul, coeff_C_mul, ih e k, h]
      rw [coeff_derivative, coeff_derivative] at hd
      have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      exact mul_right_cancel₀ hn hd
  funext r
  apply Units.ext
  ext i k
  rw [← hu.mat_eval_apply, ← hv.mat_eval_apply]
  congr 1
  exact Polynomial.ext fun n => hcoeff n i k

section Velocity

open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite Langlands.GroupScheme
open Langlands.Stabilization.Elliptic.QuasiSplitRealization Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

variable {G : GroupScheme (Spec (CommRingCat.of ℂ))} [IsAffineHom G.X.hom]
  (f : VectorGroup.groupScheme (CommRingCat.of ℂ) 1 ⟶ G)

/-- The point of `G` with values in `ℂ[X]` given by the coordinate `X` of `𝔾_a` and `f`. -/
def polyPoint : Lie.AffinePoints G (Polynomial ℂ) :=
  VectorGroup.scalarPoint (CommRingCat.of ℂ) _
      ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℂ))).inv Polynomial.X) ≫ f.hom.hom

/-- The complex points `r ↦ f(r)` of a homomorphism `f : 𝔾_a → G`. -/
def curvePoint (r : ℂ) : rationalPoints G :=
  rationalPoints.map f (VectorGroup.scalarPoint (CommRingCat.of ℂ) (Over.mk (𝟙 _))
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv r))

omit [IsAffineHom G.X.hom] in
theorem algSpec_map_comp_polyPoint {A : Type} [CommRing A] [Algebra ℂ A]
    (φ : Polynomial ℂ →ₐ[ℂ] A) :
    (algSpec (CommRingCat.of ℂ)).map (CommAlgCat.ofHom φ).op ≫ polyPoint f =
      VectorGroup.scalarPoint (CommRingCat.of ℂ) _
          ((Scheme.ΓSpecIso (CommRingCat.of A)).inv (φ Polynomial.X)) ≫ f.hom.hom := by
  rw [polyPoint, ← Category.assoc]
  congr 1
  refine (VectorGroup.scalarPoint_comp _ _ _).trans ?_
  congr 1
  have h := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ.toRingHom)
  exact (congrArg (fun g => g.hom Polynomial.X) h).symm

omit [IsAffineHom G.X.hom] in
theorem curvePoint_add (r s : ℂ) : curvePoint f (r + s) = curvePoint f r * curvePoint f s := by
  rw [curvePoint, curvePoint, curvePoint, ← map_mul, map_add]
  congr 1
  exact VectorGroup.points_ext fun j => by
    rw [VectorGroup.coordinates_mul, Pi.add_apply, VectorGroup.coordinates_scalarPoint,
      VectorGroup.coordinates_scalarPoint, VectorGroup.coordinates_scalarPoint]

omit [IsAffineHom G.X.hom] in
theorem rationalPointEquiv_eq_comp {X : Over (Spec (CommRingCat.of ℂ))}
    (p : RationalPoint ℂ X) :
    rationalPointEquiv ℂ X p = (ringTestSelfIso ℂ).hom ≫ p := by
  change (ringTestSelfIso ℂ).symm.inv ≫ p ≫ (Iso.refl X).hom = _
  simp

theorem rationalPointEquiv_scalarPoint (c : ℂ) :
    rationalPointEquiv ℂ _ (VectorGroup.scalarPoint (CommRingCat.of ℂ) (Over.mk (𝟙 _))
        ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) =
      VectorGroup.scalarPoint (CommRingCat.of ℂ) (ringTest ℂ ℂ)
        ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c) := by
  rw [rationalPointEquiv_eq_comp]
  exact VectorGroup.scalarPoint_comp _ _ _

omit [IsAffineHom G.X.hom] in
/-- The polynomial point `polyPoint f` specializes at `X = r` to the complex point `f(r)`. -/
theorem polyPoint_spec (r : ℂ) :
    (algSpec (CommRingCat.of ℂ)).map (CommAlgCat.ofHom (Polynomial.aeval r)).op ≫ polyPoint f =
      rationalPointEquiv ℂ G.X (curvePoint f r) := by
  rw [algSpec_map_comp_polyPoint, Polynomial.aeval_X, curvePoint, rationalPoints.map_apply,
    rationalPointEquiv_natural, rationalPointEquiv_scalarPoint]
  rfl

omit [IsAffineHom G.X.hom] in
theorem polynomialSubgroup_curvePoint : PolynomialSubgroup (curvePoint f) :=
  ⟨curvePoint_add f, polyPoint f, polyPoint_spec f⟩

omit [IsAffineHom G.X.hom] in
/-- The point `polyPoint f` specializes at `X = ε` to the image under `f` of the standard tangent
vector of `𝔾_a`. -/
theorem epsPoint_eq :
    (algSpec (CommRingCat.of ℂ)).map
        (CommAlgCat.ofHom (Polynomial.aeval (DualNumber.eps : DualNumber ℂ))).op ≫ polyPoint f =
      (Lie.targetMap f (CommRingCat.of ℂ) (VectorGroup.standardEpsilon ℂ).toMul).val := by
  rw [algSpec_map_comp_polyPoint, Polynomial.aeval_X]
  change _ = (VectorGroup.standardEpsilon ℂ).toMul.val ≫ f.hom.hom
  rw [VectorGroup.standardEpsilon_val_eq_scalarPoint]
  rfl

local instance : IsAffineHom (VectorGroup.groupScheme (CommRingCat.of ℂ) 1).X.hom :=
  VectorGroup.isAffineHom_groupScheme (CommRingCat.of ℂ) 1

variable {n : Type} [Fintype n] [DecidableEq n] (ρ : MatrixRepresentation G n)

omit [IsAffineHom G.X.hom] in
/-- The polynomial entries of the matrix curve `r ↦ ρ(f(r))` are the entries of `ρ(polyPoint f)`. -/
theorem mat_curve_eq (i k : n) :
    (polyCurve_of_polynomialSubgroup ρ (polynomialSubgroup_curvePoint f)).mat i k =
      (ρ.affineMatrix (CommAlgCat.of ℂ ℂ[X]) (polyPoint f)).val i k := by
  apply Polynomial.funext
  intro r
  rw [PolyCurve.mat_eval_apply, Function.comp_apply, Plancherel.rationalMatrix_eq_affineMatrix,
    ← polyPoint_spec, MatrixRepresentation.affineMatrix_naturality,
    ← Polynomial.coe_aeval_eq_eval]
  rfl

/-- The velocity of the matrix curve `r ↦ ρ(f(r))` is the differential of `ρ` at the tangent
vector `df(ε)`. -/
theorem velocity_curve :
    (polyCurve_of_polynomialSubgroup ρ (polynomialSubgroup_curvePoint f)).velocity =
      ρ.kernelDifferential (CommRingCat.of ℂ)
        (Lie.targetMapLinear f (CommRingCat.of ℂ) (VectorGroup.standardEpsilon ℂ)) := by
  ext i k
  rw [PolyCurve.velocity, Matrix.map_apply, mat_curve_eq, ← snd_aeval_eps,
    MatrixRepresentation.kernelDifferential_apply]
  have h1 := MatrixRepresentation.affineMatrix_naturality ρ
    (CommAlgCat.ofHom (Polynomial.aeval (DualNumber.eps : DualNumber ℂ))) (polyPoint f)
  rw [epsPoint_eq, Lie.affineMatrix_lieKernel_eq] at h1
  have h2 := congrArg (fun g => GeneralLinear.DualNumber.coefficients g i k) h1
  simp only [GeneralLinear.DualNumber.coefficients_matrixUnit] at h2
  exact h2.symm

end Velocity

/-! ### Reducedness and transport of root homomorphisms -/

section Pairings

/-- Reducedness of a root pairing over `ℤ` is invariant under equivalence. -/
theorem isReduced_of_equiv {ι₁ ι₂ M₁ N₁ M₂ N₂ : Type*} [AddCommGroup M₁] [AddCommGroup N₁]
    [AddCommGroup M₂] [AddCommGroup N₂] {P₁ : RootPairing ι₁ ℤ M₁ N₁}
    {P₂ : RootPairing ι₂ ℤ M₂ N₂} (f : RootPairing.Equiv P₁ P₂) (h : P₁.IsReduced) :
    P₂.IsReduced := by
  rw [RootPairing.isReduced_iff] at h ⊢
  intro i j hij
  obtain ⟨i, rfl⟩ := f.indexEquiv.surjective i
  obtain ⟨j, rfl⟩ := f.indexEquiv.surjective j
  rw [← RootPairing.Hom.root_weightMap_apply, ← RootPairing.Hom.root_weightMap_apply] at hij ⊢
  have hij' : ¬ LinearIndependent ℤ ![P₁.root i, P₁.root j] := by
    intro h'
    apply hij
    convert h'.map' f.weightEquiv.toLinearMap f.weightEquiv.ker using 1
    funext k
    fin_cases k <;> rfl
  rcases h i j hij' with h1 | h1
  · exact Or.inl (by rw [h1])
  · exact Or.inr (by rw [h1, map_neg])

/-- The weight space of a root pairing over `ℤ` is torsion free: it embeds in the dual of the
coweight space. -/
theorem isTorsionFree_weight {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing ι ℤ M N) : Module.IsTorsionFree ℤ M := by
  have : Module.IsReflexive ℤ M := .of_isPerfPair P.toLinearMap
  infer_instance

/-- A root pairing over `ℤ` whose flip is reduced is reduced. -/
theorem isReduced_of_flip {ι M N : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing ι ℤ M N) (h : P.flip.IsReduced) : P.IsReduced := by
  have := isTorsionFree_weight P
  have := isTorsionFree_weight P.flip
  exact RootPairing.instFlipIsReduced (P := P.flip)

end Pairings

section Transport

open LocalDuality TransferFactor Parameter Generic

/-- Root homomorphisms for `j'` and `y'` are root homomorphisms for `j` and `eY⁻¹ y'`, when
`j' t = j (t ∘ eY)`. -/
theorem isDualRootHom_of_comp {W : Type*} [Group W] {Y Y' : Type*} [AddCommGroup Y]
    [AddCommGroup Y'] {n : ℕ} {grp : Subgroup (ComplexGL n × W)} (eY : Y ≃+ Y')
    {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n} {j' : (Multiplicative Y' →* ℂˣ) →* ComplexGL n}
    (hj : ∀ t, j' t = j (t.comp eY.toAddMonoidHom.toMultiplicative)) {y' : Y'}
    {u : Multiplicative ℂ →* ComplexGL n} (hu : IsDualRootHom grp j' y' u) :
    IsDualRootHom grp j (eY.symm y') u := by
  refine ⟨hu.1, fun t c => ?_⟩
  have key := hu.2 (t.comp eY.symm.toAddMonoidHom.toMultiplicative) c
  have ht : (t.comp eY.symm.toAddMonoidHom.toMultiplicative).comp
      eY.toAddMonoidHom.toMultiplicative = t := by
    ext z
    simp
  rw [hj, ht] at key
  exact key

end Transport

section Line

/-- A linear equivalence `k ≃ W` onto a line `W` sending `1` to a given nonzero vector `v` of
`W`: the given equivalence `ψ` precomposed with multiplication by `ψ⁻¹(v)`. -/
def lineEquiv {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {W : Submodule k V}
    (ψ : k ≃ₗ[k] W) (v : V) (hv : v ∈ W) (h0 : v ≠ 0) : k ≃ₗ[k] W :=
  (LinearEquiv.smulOfNeZero k k (ψ.symm ⟨v, hv⟩) (by
    intro h
    apply h0
    have := ψ.apply_symm_apply ⟨v, hv⟩
    rw [h, map_zero] at this
    exact (congrArg Subtype.val this).symm)).trans ψ

theorem lineEquiv_one_val {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {W : Submodule k V} (ψ : k ≃ₗ[k] W) (v : V) (hv : v ∈ W) (h0 : v ≠ 0) :
    (lineEquiv ψ v hv h0 1).val = v := by
  simp [lineEquiv]

end Line

end Repin

section Dual

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj
open Langlands.GroupScheme LocalDuality TransferFactor Parameter Generic
open Langlands.Stabilization.Elliptic.DualModelConstruction RootsForward

universe u v w

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {I : Type v}
  {P : SplitPairing F K T I} {b : P.Base}
  {W : Type w} [Group W] {L : MatrixLGroup W}

namespace PinnedDualGroup

variable (D : PinnedDualGroup P b L)

/-- A nontrivial root homomorphism `u` for the dual torus `j(T̂)` and a nonzero cocharacter `y`
is a polynomial one-parameter subgroup whose velocity is the differential of a nonzero Lie
vector of the weight `χ` of `T̂` matched with `y`. -/
theorem exists_lieVector_of_isDualRootHom
    {y : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)}
    (hy : y ≠ 0) {u : Multiplicative ℂ →* ComplexGL L.n} (hu1 : u ≠ 1)
    (hu : IsDualRootHom L.group D.torusEmbedding y u) :
    ∃ (hv : PolyCurve (fun r => u (ofAdd r))) (χ : characterLattice D.pinning.torus)
      (ℓ : Additive (lieKernel D.group ℂ)),
      D.datum.weightMap χ = y ∧ ℓ ∈ weightSpace D.pinning.inclusion χ ∧ ℓ ≠ 0 ∧
        D.rep.kernelDifferential ℂ ℓ = hv.velocity := by
  classical
  have hyt := zsmul_eq_zero_of_ne_zero D hy
  let v : ℂ → GL (Fin L.n) ℂ := fun r => u (ofAdd r)
  have hadd : ∀ r s, v (r + s) = v r * v s := fun r s => by
    simp only [v, ofAdd_add, map_mul]
  have hconj : ∀ t r, D.torusEmbedding t * v r * (D.torusEmbedding t)⁻¹ =
      v ((t (ofAdd y) : ℂ) * r) := fun t r => hu.2 t (ofAdd r)
  have hmem : ∀ r, v r ∈ D.matrix.range := by
    intro r
    have h : u (ofAdd r) ∈ L.dual := hu.1 (ofAdd r)
    rw [D.dual_eq] at h
    exact h
  -- a basis of weight vectors of the maximal torus of the pinning
  have hint : DirectSum.IsInternal (D.pinning.representationWeightSpace D.rep) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (SplitPinning.iSupIndep_representationWeightSpace (p := D.pinning) D.rep)
      (D.pinning.iSup_representationWeightSpace_eq_top D.rep)
  let B := hint.collectedBasis fun κ =>
    Module.Free.chooseBasis ℂ (D.pinning.representationWeightSpace D.rep κ)
  have hfin := Module.Finite.finite_basis B
  let _ := Fintype.ofFinite (Σ κ : characterLattice D.pinning.torus,
    Module.Free.ChooseBasisIndex ℂ (D.pinning.representationWeightSpace D.rep κ))
  have hBmem : ∀ i, B i ∈ D.pinning.representationWeightSpace D.rep i.1 :=
    fun i => hint.collectedBasis_mem _ i
  let wt : (Σ κ : characterLattice D.pinning.torus,
      Module.Free.ChooseBasisIndex ℂ (D.pinning.representationWeightSpace D.rep κ)) →
      cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T) :=
    fun i => D.datum.weightMap i.1
  have hB : ∀ t i, (D.torusEmbedding t : Matrix (Fin L.n) (Fin L.n) ℂ) *ᵥ B i =
      (t (ofAdd (wt i)) : ℂ) • B i := fun t i => D.torusEmbedding_mulVec_of_mem (hBmem i) t
  -- the curve is polynomial, injective, with nonzero velocity
  have hv : PolyCurve v :=
    polyCurve_of_laurent v hadd (laurent_entries_of_eigenbasis hyt D.torusEmbedding v hconj B wt hB)
  have hne : ∃ r, v r ≠ 1 := by
    by_contra h
    push Not at h
    exact hu1 (MonoidHom.ext fun c => h (toAdd c))
  have hinj := injective_of_conj hyt D.torusEmbedding v hadd hconj hne
  have hV0 : hv.velocity ≠ 0 := hv.velocity_ne_zero hinj
  -- the velocity shifts the weights by the character `χ` matched with `y`
  obtain ⟨χ, hχ⟩ := D.datum.bijective_weightMap.2 y
  have hshift : Matrix.toLin' hv.velocity ∈ D.pinning.representationWeightShift D.rep χ := by
    intro κ w hw
    have heig : ∀ t, (D.torusEmbedding t : Matrix (Fin L.n) (Fin L.n) ℂ) *ᵥ (hv.velocity *ᵥ w) =
        (t (ofAdd (y + D.datum.weightMap κ)) : ℂ) • (hv.velocity *ᵥ w) := by
      intro t
      have hc := velocity_conj hv (D.torusEmbedding t) _ (hconj t)
      have h1 : (D.torusEmbedding t : Matrix (Fin L.n) (Fin L.n) ℂ) * hv.velocity =
          (t (ofAdd y) : ℂ) • (hv.velocity * (D.torusEmbedding t : Matrix (Fin L.n) (Fin L.n) ℂ)) := by
        rw [← smul_mul_assoc, ← hc, mul_assoc _ _ (D.torusEmbedding t : Matrix (Fin L.n) (Fin L.n) ℂ),
          ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
      rw [Matrix.mulVec_mulVec, h1, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
        D.torusEmbedding_mulVec_of_mem hw, Matrix.mulVec_smul, smul_smul, ofAdd_add, map_mul,
        Units.val_mul]
    rw [Matrix.toLin'_apply, ← B.sum_repr (hv.velocity *ᵥ w)]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : B.repr (hv.velocity *ᵥ w) i = 0
    · rw [hi, zero_smul]
      exact Submodule.zero_mem _
    · have hwi := wt_eq_of_repr_ne_zero D.torusEmbedding B wt hB heig hi
      have hκ : i.1 = κ + χ :=
        D.datum.bijective_weightMap.1 (by rw [map_add, hχ, add_comm]; exact hwi)
      exact Submodule.smul_mem _ _ (hκ ▸ hBmem i)
  -- the velocity is the differential of a Lie vector of weight `χ`, so `χ` is a root
  obtain ⟨ℓ, hℓ⟩ := D.exists_kernelDifferential_eq_velocity hv hmem
  have hmono : Mono D.rep.hom.hom := D.isClosedSubgroup.mono_overHom
  have hℓw := D.pinning.mem_weightSpace_of_kernelDifferential_mem_representationWeightShift
    D.rep hmono χ ℓ (hℓ ▸ hshift)
  have hℓ0 : ℓ ≠ 0 := by
    intro h0
    apply hV0
    rw [← hℓ, h0, map_zero]
  exact ⟨hv, χ, ℓ, hχ, hℓw, hℓ0, hℓ⟩

/-- A simple root embedding of `D` is a homomorphism `u` whose matrix curve is polynomial with
velocity the differential of the pinned root vector. -/
theorem rootEmbedding_eq_of_velocity {i : I} (hi : i ∈ b.support)
    {u : Multiplicative ℂ →* ComplexGL L.n} (hv : PolyCurve (fun r => u (ofAdd r)))
    (h : D.rep.kernelDifferential (CommRingCat.of ℂ)
        (D.pinning.pinning.rootVector ⟨_, D.mem_pinning_base hi⟩) = hv.velocity) :
    D.rootEmbedding i = u := by
  let N := D.pinning.normalizedSimpleRootParametrizations ⟨_, D.mem_pinning_base hi⟩
  have hvel := Repin.velocity_curve N.hom D.rep
  rw [N.derivative, h] at hvel
  have heq := Repin.eq_of_velocity_eq _ hv hvel
  rw [D.rootEmbedding_of_mem hi]
  refine MonoidHom.ext fun c => ?_
  exact congrFun heq (toAdd c)

/-- A trivialization of the Lie line of a root `α` of the maximal torus of the pinning. -/
def rootLine (a : D.pinning.rootIndex) :
    ℂ ≃ₗ[ℂ] weightSpace D.pinning.inclusion (D.pinning.rootDatum.root a) :=
  Classical.choice (splitRootLieLine.{0} ℂ D.group D.pinning.isConnectedReductive D.pinning.torus
    D.pinning.isSplitTorus D.pinning.inclusion D.pinning.isMaximalTorus _
    (by rw [← D.pinning.isRootDatum.2.1]; exact ⟨a, rfl⟩))

/-- The root-line trivializations of a base `c` of the root datum of the pinning sending `1` to
given nonzero root vectors `ℓ a`. -/
def linePinning (c : D.pinning.rootDatum.Base)
    (ℓ : c.support → Additive (lieKernel D.group (CommRingCat.of ℂ)))
    (hℓw : ∀ a : c.support,
      ℓ a ∈ weightSpace D.pinning.inclusion (D.pinning.rootDatum.root (a : D.pinning.rootIndex)))
    (hℓ0 : ∀ a, ℓ a ≠ 0) : RootPinning D.pinning.inclusion D.pinning.rootDatum c where
  trivialization a := Repin.lineEquiv (D.rootLine a) (ℓ a) (hℓw a) (hℓ0 a)

theorem linePinning_rootVector (c : D.pinning.rootDatum.Base)
    (ℓ : c.support → Additive (lieKernel D.group (CommRingCat.of ℂ)))
    (hℓw : ∀ a : c.support,
      ℓ a ∈ weightSpace D.pinning.inclusion (D.pinning.rootDatum.root (a : D.pinning.rootIndex)))
    (hℓ0 : ∀ a, ℓ a ≠ 0) (a : c.support) :
    (D.linePinning c ℓ hℓw hℓ0).rootVector a = ℓ a :=
  Repin.lineEquiv_one_val (D.rootLine a) (ℓ a) (hℓw a) (hℓ0 a)

section Repinning

variable {T' : CommGroupScheme (Spec (CommRingCat.of F))} {I' : Type v}
  {P' : SplitPairing F K T' I'} (b' : P'.Base) (e : RootPairing.Equiv P.flip P'.flip)

/-- The base of the root datum of the pinning matched with `b'` through `e ∘ D.datum`. -/
def repinBase : D.pinning.rootDatum.Base :=
  b'.flip.map (RootPairing.Equiv.symm _ _ (RootPairing.Equiv.comp e D.datum))

theorem mem_repinBase_iff (a : D.pinning.rootIndex) :
    a ∈ (D.repinBase b' e).support ↔
      (RootPairing.Equiv.comp e D.datum).indexEquiv a ∈ b'.support := by
  classical
  rw [repinBase, RootPairing.Base.support_map_eq, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simpa using hi
  · intro h
    exact ⟨_, h, by simp⟩

/-- Precomposition with `e` on the dual tori: `t ↦ t ∘ e`. -/
def dualComp : SplitDual F K T' →* SplitDual F K T where
  toFun t := t.comp e.weightMap.toAddMonoidHom.toMultiplicative
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The pinned dual group of `(P', b')` with the group, representation and maximal torus of `D`,
the root datum read through `e`, the base `c` and the root-line trivializations `τ`. -/
def repinned (c : D.pinning.rootDatum.Base)
    (hc : ∀ a, a ∈ c.support ↔ (RootPairing.Equiv.comp e D.datum).indexEquiv a ∈ b'.support)
    (τ : RootPinning D.pinning.inclusion D.pinning.rootDatum c) : PinnedDualGroup P' b' L where
  group := D.group
  affine := D.affine
  pinning := { D.pinning with base := c, pinning := τ }
  rep := D.rep
  isClosedSubgroup := D.isClosedSubgroup
  datum := RootPairing.Equiv.comp e D.datum
  mem_base_iff := hc
  dual_eq := D.dual_eq
  torusPoint := D.torusPoint.comp (dualComp e)
  characterValues_torusPoint t χ := D.characterValues_torusPoint (dualComp e t) χ

/-- The simple roots of `b'` give nonzero Lie vectors of the matched roots of the pinning. -/
theorem exists_lieVector_repin {j : SplitDual F K T' →* ComplexGL L.n}
    {x : I' → Multiplicative ℂ →* ComplexGL L.n}
    (hj : ∀ t, j t = D.torusEmbedding (t.comp e.weightMap.toAddMonoidHom.toMultiplicative))
    (hx : ∀ i ∈ b'.support,
      IsDualRootHom L.group j (P'.coroot i) (x i) ∧ Function.Injective (x i))
    (a : D.pinning.rootIndex) (ha : (RootPairing.Equiv.comp e D.datum).indexEquiv a ∈ b'.support) :
    ∃ (hv : PolyCurve (fun r => x ((RootPairing.Equiv.comp e D.datum).indexEquiv a) (ofAdd r)))
      (ℓ : Additive (lieKernel D.group (CommRingCat.of ℂ))),
      ℓ ∈ weightSpace D.pinning.inclusion (D.pinning.rootDatum.root a) ∧ ℓ ≠ 0 ∧
        D.rep.kernelDifferential (CommRingCat.of ℂ) ℓ = hv.velocity := by
  set i' := (RootPairing.Equiv.comp e D.datum).indexEquiv a
  obtain ⟨hu, hinj⟩ := hx i' ha
  have hu' := Repin.isDualRootHom_of_comp e.weightEquiv.toAddEquiv hj hu
  have hroot : D.datum.weightMap (D.pinning.rootDatum.root a) =
      e.weightEquiv.toAddEquiv.symm (P'.coroot i') := by
    rw [AddEquiv.eq_symm_apply]
    change e.weightMap (D.datum.weightMap (D.pinning.rootDatum.root a)) = _
    rw [RootPairing.Hom.root_weightMap_apply, RootPairing.Hom.root_weightMap_apply]
    rfl
  have hy : e.weightEquiv.toAddEquiv.symm (P'.coroot i') ≠ 0 := by
    intro h
    apply P'.ne_zero' i'
    exact e.weightEquiv.toAddEquiv.symm.injective (h.trans (map_zero _).symm)
  have hu1 : x i' ≠ 1 := by
    intro h
    have h10 : x i' (ofAdd (1 : ℂ)) = x i' (ofAdd 0) := by simp [h]
    exact one_ne_zero (ofAdd.injective (hinj h10))
  obtain ⟨hv, χ, ℓ, hχ, hℓw, hℓ0, hℓd⟩ := D.exists_lieVector_of_isDualRootHom hy hu1 hu'
  obtain rfl : χ = D.pinning.rootDatum.root a :=
    D.datum.bijective_weightMap.1 (hχ.trans hroot.symm)
  exact ⟨hv, ℓ, hℓw, hℓ0, hℓd⟩

end Repinning

end PinnedDualGroup

/-- Repinning: the torus embedding `j = D.torusEmbedding ∘ e^*` and root homomorphisms `x i` for
the simple coroots of `b'` are the torus embedding and simple root embeddings of a pinned dual
group of `(P', b')`, and `P'` is reduced. -/
theorem PinnedDualGroup.repin : PinnedDualGroup.RepinStatement.{u, v, w} := by
  intro F K _ _ _ T T' I I' P b P' b' W _ L D e j x hj hx
  classical
  have hc := D.mem_repinBase_iff b' e
  choose hv ℓ hℓw hℓ0 hℓd using fun a : (D.repinBase b' e).support =>
    D.exists_lieVector_repin b' e hj hx a ((hc a).mp a.2)
  let D' := D.repinned b' e (D.repinBase b' e) hc (D.linePinning _ ℓ hℓw hℓ0)
  have : Finite I' := Finite.of_equiv _ (RootPairing.Equiv.comp e D.datum).indexEquiv
  refine ⟨Repin.isReduced_of_flip P'
      (Repin.isReduced_of_equiv (RootPairing.Equiv.comp e D.datum) D.pinning.isReduced),
    D', MonoidHom.ext fun t => (hj t).symm, fun i hi => ?_⟩
  have h := D'.rootEmbedding_eq_of_velocity hi (hv ⟨_, D'.mem_pinning_base hi⟩)
    ((congrArg (D.rep.kernelDifferential (CommRingCat.of ℂ))
      (D.linePinning_rootVector _ ℓ hℓw hℓ0 ⟨_, D'.mem_pinning_base hi⟩)).trans (hℓd _))
  exact h.trans (congrArg x ((RootPairing.Equiv.comp e D.datum).indexEquiv.apply_symm_apply i))

end Dual


end Langlands.Endoscopy.Cover
