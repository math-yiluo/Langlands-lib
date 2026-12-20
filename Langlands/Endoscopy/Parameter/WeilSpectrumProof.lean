import Langlands.Endoscopy.Parameter.WeilSpectrum
import Langlands.Endoscopy.Parameter.ConjugateDualityPairing
import Langlands.Representation.RealReductive.CompactFiniteDimensionalUnitary
import Langlands.LocalFactor.UnitaryWeilDeligne
import Langlands.Weil.Representation.UnitaryProof
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! # Proof of the Weil spectrum statement -/

noncomputable section

universe u v

namespace Langlands.Endoscopy.Parameter.WeilSpectrumProof

open Polynomial

section Unitary

variable {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]

omit [FiniteDimensional ℂ U] in
/-- An operator preserving a positive definite Hermitian form has its eigenvalues on the
unit circle. -/
theorem norm_eq_one_of_hasEigenvalue (h : InnerProductSpace.Core ℂ U) (T : Module.End ℂ U)
    (hT : ∀ v w, h.inner (T v) (T w) = h.inner v w) {z : ℂ} (hz : T.HasEigenvalue z) :
    ‖z‖ = 1 := by
  let := h
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  have hTv : T v = z • v := hv.apply_eq_smul
  have hi : h.inner v v ≠ 0 := fun h0 => hv.2 (h.definite v h0)
  have hscale : h.inner v v = (‖z‖ ^ 2 : ℂ) * h.inner v v := by
    calc
      h.inner v v = h.inner (T v) (T v) := (hT v v).symm
      _ = (‖z‖ ^ 2 : ℂ) * h.inner v v := by
        rw [hTv, h.smul_left, InnerProductSpace.Core.inner_smul_right, ← mul_assoc,
          Complex.conj_mul']
  have hs : (1 : ℂ) = (‖z‖ ^ 2 : ℂ) := by
    apply mul_right_cancel₀ hi
    simpa only [one_mul] using hscale
  have hs' : (1 : ℝ) = ‖z‖ ^ 2 := by exact_mod_cast hs
  nlinarith [norm_nonneg z]

/-- An operator preserving a positive definite Hermitian form is semisimple: the orthogonal
complement of an invariant subspace is invariant. -/
theorem isSemisimple_of_preserves (h : InnerProductSpace.Core ℂ U) (T : Module.End ℂ U)
    (hT : ∀ v w, h.inner (T v) (T w) = h.inner v w) : T.IsSemisimple := by
  let := h
  let : NormedAddCommGroup U := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ U := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℂ U)
  have hinner (v w : U) : inner ℂ v w = h.inner v w := rfl
  have hinj : Function.Injective T := by
    intro v w hvw
    rw [← sub_eq_zero]
    apply h.definite
    rw [← hT, map_sub, hvw, sub_self]
    exact InnerProductSpace.Core.inner_zero_left _
  rw [Module.End.isSemisimple_iff]
  intro p hp
  have : CompleteSpace p := FiniteDimensional.complete ℂ p
  refine ⟨pᗮ, ?_, Submodule.isCompl_orthogonal p⟩
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  intro v hv
  rw [Submodule.mem_orthogonal]
  intro u hu
  have hres : Function.Injective (T.restrict hp) := by
    intro a b hab
    exact Subtype.ext (hinj (congrArg Subtype.val hab))
  obtain ⟨u', hu'⟩ := LinearMap.injective_iff_surjective.mp hres ⟨u, hu⟩
  have hTu : T u' = u := congrArg Subtype.val hu'
  rw [← hTu, hinner, hT, ← hinner]
  exact (Submodule.mem_orthogonal p v).mp hv u' u'.2

/-- For a semisimple operator the multiplicity of a root of the characteristic polynomial is
the dimension of the eigenspace. -/
theorem count_roots_charpoly [DecidableEq ℂ] (T : Module.End ℂ U) (hT : T.IsSemisimple)
    (z : ℂ) : (LinearMap.charpoly T).roots.count z = Module.finrank ℂ (T.eigenspace z) := by
  rw [Polynomial.count_roots, ← LinearMap.finrank_maxGenEigenspace_eq,
    hT.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace]

/-- A homomorphism into `GL_N(ℂ)` with relatively compact image preserves a positive definite
Hermitian form on the coordinate space, by averaging over the compact closure of the image. -/
theorem exists_core_of_isCompact {W : Type*} [Group W] {N : ℕ} (r : W →* ComplexGL N)
    (hr : IsCompact (closure (Set.range r))) :
    ∃ h : InnerProductSpace.Core ℂ (ULift.{v} (Fin N → ℂ)), ∀ w x y,
      h.inner (wdCoordinates.{v} N (r w).val x) (wdCoordinates.{v} N (r w).val y) =
        h.inner x y := by
  let K : Subgroup (ComplexGL N) := r.range.topologicalClosure
  have hK : IsCompact (K : Set (ComplexGL N)) := by
    rw [Subgroup.topologicalClosure_coe, MonoidHom.coe_range]
    exact hr
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let A : K →* Module.End ℂ (ULift.{v} (Fin N → ℂ)) :=
    (wdCoordinates.{v} N).toMonoidHom.comp ((Units.coeHom _).comp K.subtype)
  have hA : ∀ (x : ULift.{v} (Fin N → ℂ)) (ℓ : ULift.{v} (Fin N → ℂ) →ₗ[ℂ] ℂ),
      Continuous fun m => ℓ (A m x) := by
    intro x ℓ
    let L : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ :=
      ℓ ∘ₗ LinearMap.applyₗ x ∘ₗ (wdCoordinates.{v} N).toLinearMap
    exact L.continuous_of_finiteDimensional.comp
      (Units.continuous_val.comp continuous_subtype_val)
  obtain ⟨σ, e, -, hu, he⟩ :=
    Langlands.RealReductive.exists_unitary_hilbertRepresentation_of_compact.{_, _, 0} A hA
  refine ⟨{ inner := fun x y => inner ℂ (e x) (e y)
            conj_inner_symm := fun x y => inner_conj_symm (e x) (e y)
            re_inner_nonneg := fun x => inner_self_nonneg
            add_left := fun x y z => by simp only [map_add, inner_add_left]
            smul_left := fun x y c => by simp only [map_smul, inner_smul_left]
            definite := fun x hx => e.injective (by
              rw [map_zero]
              exact inner_self_eq_zero.mp hx) }, ?_⟩
  intro w x y
  have hmem : r w ∈ K := subset_closure ⟨w, rfl⟩
  change inner ℂ (e (A ⟨r w, hmem⟩ x)) (e (A ⟨r w, hmem⟩ y)) = inner ℂ (e x) (e y)
  rw [← he, ← he, hu]

end Unitary

section Eig

variable {G : Type*} [Group G] {ν : G →* ℂˣ}

/-- The vectors killed by the monodromy, fixed by `I` and on which `g` acts by `z`. -/
def eig (B : WeilDeligneRepresentation ℂ G ν) (I : Subgroup G) (g : G) (z : ℂ) :
    Submodule ℂ B where
  carrier := {v | B.monodromy v = 0 ∧ (∀ i ∈ I, B.representation i v = v) ∧
    B.representation g v = z • v}
  add_mem' := by
    rintro v w ⟨hv1, hv2, hv3⟩ ⟨hw1, hw2, hw3⟩
    refine ⟨by rw [map_add, hv1, hw1, add_zero], fun i hi => ?_, ?_⟩
    · rw [map_add, hv2 i hi, hw2 i hi]
    · rw [map_add, hv3, hw3, smul_add]
  zero_mem' := by
    refine ⟨map_zero _, fun i _ => map_zero _, ?_⟩
    rw [map_zero, smul_zero]
  smul_mem' := by
    rintro c v ⟨hv1, hv2, hv3⟩
    refine ⟨by rw [map_smul, hv1, smul_zero], fun i hi => ?_, ?_⟩
    · rw [map_smul, hv2 i hi]
    · rw [map_smul, hv3, smul_comm]

theorem mem_eig {B : WeilDeligneRepresentation ℂ G ν} {I : Subgroup G} {g : G} {z : ℂ}
    {v : B} : v ∈ eig B I g z ↔ B.monodromy v = 0 ∧ (∀ i ∈ I, B.representation i v = v) ∧
      B.representation g v = z • v := Iff.rfl

/-- The eigenspaces of the kernel operator are the joint eigenspaces `eig`. -/
theorem finrank_eigenspace_kernelOperator (B : WeilDeligneRepresentation ℂ G ν)
    (I : Subgroup G) [I.Normal] (g : G) (z : ℂ) :
    Module.finrank ℂ ((LocalFactor.WeilDeligne.kernelOperator B I g).eigenspace z) =
      Module.finrank ℂ (eig B I g z) := by
  let ι : B.inertiaKernelRepresentation I →ₗ[ℂ] B :=
    (B.kernelInclusion).toLinearMap ∘ₗ
      (FiniteRepresentation.invariantsInclusion I B.kernelRepresentation).toLinearMap
  have hι : Function.Injective ι := by
    intro x y hxy
    exact Subtype.ext (Subtype.ext hxy)
  have hmap : ((LocalFactor.WeilDeligne.kernelOperator B I g).eigenspace z).map ι =
      eig B I g z := by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff] at hx
      refine ⟨x.val.property, fun i hi => congrArg Subtype.val (x.property ⟨i, hi⟩), ?_⟩
      have := congrArg ι hx
      exact this
    · rintro ⟨h1, h2, h3⟩
      let x : B.inertiaKernelRepresentation I := ⟨⟨v, h1⟩, fun i => Subtype.ext (h2 i.val i.property)⟩
      refine ⟨x, ?_, rfl⟩
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff]
      exact Subtype.ext (Subtype.ext h3)
  rw [← hmap]
  exact (Submodule.equivMapOfInjective ι hι _).finrank_eq

/-- An isomorphism of pairs carries `eig` into `eig`. -/
theorem map_eig_le {B B' : WeilDeligneRepresentation ℂ G ν}
    (f : WeilDeligneRepresentation.Equiv B B') (I : Subgroup G) (g : G) (z : ℂ) :
    (eig B I g z).map f.representationEquiv.toLinearEquiv.toLinearMap ≤ eig B' I g z := by
  rintro _ ⟨v, ⟨h1, h2, h3⟩, rfl⟩
  have hN : B'.monodromy (f.representationEquiv v) = f.representationEquiv (B.monodromy v) :=
    (LinearMap.congr_fun f.comm_monodromy v).symm
  have hR (x : G) (w : B) : B'.representation x (f.representationEquiv w) =
      f.representationEquiv (B.representation x w) :=
    (Representation.IntertwiningMap.isIntertwining _ _
      f.representationEquiv.toIntertwiningMap x w).symm
  refine ⟨?_, fun i hi => ?_, ?_⟩
  · change B'.monodromy (f.representationEquiv v) = 0
    rw [hN, h1, map_zero]
  · change B'.representation i (f.representationEquiv v) = f.representationEquiv v
    rw [hR, h2 i hi]
  · change B'.representation g (f.representationEquiv v) = z • f.representationEquiv v
    rw [hR, h3, map_smul]

/-- Isomorphic pairs have joint eigenspaces of equal dimension. -/
theorem finrank_eig_eq_of_equiv {B B' : WeilDeligneRepresentation ℂ G ν}
    (f : WeilDeligneRepresentation.Equiv B B') (I : Subgroup G) (g : G) (z : ℂ) :
    Module.finrank ℂ (eig B I g z) = Module.finrank ℂ (eig B' I g z) := by
  apply le_antisymm
  · rw [(Submodule.equivMapOfInjective _
      f.representationEquiv.toLinearEquiv.injective (eig B I g z)).finrank_eq]
    exact Submodule.finrank_mono (map_eig_le f I g z)
  · rw [(Submodule.equivMapOfInjective _
      f.symm.representationEquiv.toLinearEquiv.injective (eig B' I g z)).finrank_eq]
    exact Submodule.finrank_mono (map_eig_le f.symm I g z)

/-- On vectors fixed by a normal subgroup `I`, elements of the same `I`-coset act alike. -/
theorem representation_eq_of_coset (B : WeilDeligneRepresentation ℂ G ν) (I : Subgroup G)
    [hI : I.Normal] {g h : G} (hgh : h * g⁻¹ ∈ I) {v : B}
    (hv : ∀ i ∈ I, B.representation i v = v) : B.representation h v = B.representation g v := by
  have hmem : g⁻¹ * h ∈ I := by
    have := hI.conj_mem _ hgh g⁻¹
    rwa [inv_inv, mul_assoc, mul_assoc, inv_mul_cancel, mul_one] at this
  calc B.representation h v = B.representation (g * (g⁻¹ * h)) v := by
        rw [mul_inv_cancel_left]
    _ = B.representation g (B.representation (g⁻¹ * h) v) := by
        rw [map_mul, Module.End.mul_apply]
    _ = B.representation g v := by rw [hv _ hmem]

/-- For a pair with zero monodromy carrying an invariant positive definite Hermitian form, the
Riesz map `v ↦ h(v, ·)` embeds the joint `z`-eigenspace conjugate-linearly into the joint
`conj z`-eigenspace of the dual pair. -/
theorem finrank_eig_le_dual (B : WeilDeligneRepresentation ℂ G ν)
    (h : InnerProductSpace.Core ℂ B)
    (hB : ∀ x v w, h.inner (B.representation x v) (B.representation x w) = h.inner v w)
    (hN : B.monodromy = 0) (I : Subgroup G) (g : G) (z : ℂ) :
    Module.finrank ℂ (eig B I g z) ≤
      Module.finrank ℂ (eig B.dual I g (starRingEnd ℂ z)) := by
  let := h
  let J : B →+ Module.Dual ℂ B :=
    { toFun := fun v =>
        { toFun := fun w => h.inner v w
          map_add' := fun w w' => InnerProductSpace.Core.inner_add_right _ _ _
          map_smul' := fun c w => InnerProductSpace.Core.inner_smul_right _ _ }
      map_zero' := LinearMap.ext fun w => InnerProductSpace.Core.inner_zero_left _
      map_add' := fun v v' => LinearMap.ext fun w => h.add_left _ _ _ }
  have hJsmul (c : ℂ) (v : B) : J (c • v) = starRingEnd ℂ c • J v :=
    LinearMap.ext fun w => h.smul_left _ _ _
  have hJinj : Function.Injective J := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    exact h.definite v (LinearMap.congr_fun hv v)
  have hJrep (x : G) (v : B) :
      B.dual.representation x (J v) = J (B.representation x v) := by
    apply LinearMap.ext
    intro w
    change h.inner v (B.representation x⁻¹ w) = h.inner (B.representation x v) w
    rw [← hB x v (B.representation x⁻¹ w), ← Module.End.mul_apply, ← map_mul,
      mul_inv_cancel, map_one, Module.End.one_apply]
  have hmaps (v : B) (hv : v ∈ eig B I g z) :
      J v ∈ eig B.dual I g (starRingEnd ℂ z) := by
    obtain ⟨-, h2, h3⟩ := hv
    refine ⟨?_, fun i hi => ?_, ?_⟩
    · apply LinearMap.ext
      intro w
      change -(J v (B.monodromy w)) = 0
      rw [hN, LinearMap.zero_apply, map_zero, neg_zero]
    · rw [hJrep, h2 i hi]
    · rw [hJrep, h3, hJsmul]
      rfl
  let j : eig B I g z →+ eig B.dual I g (starRingEnd ℂ z) :=
    { toFun := fun v => ⟨J v, hmaps v v.property⟩
      map_zero' := Subtype.ext J.map_zero
      map_add' := fun v w => Subtype.ext (J.map_add v w) }
  have hj : Function.Injective j := fun v w hvw =>
    Subtype.ext (hJinj (congrArg Subtype.val hvw))
  have hc (c : ℂ) (v : eig B I g z) : j (c • v) = starRingEnd ℂ c • j v :=
    Subtype.ext (hJsmul c v)
  apply Module.finrank_le_finrank_of_rank_le_rank
  · exact lift_rank_le_of_surjective_injective (starRingEnd ℂ) j
      (fun w => ⟨starRingEnd ℂ w, Complex.conj_conj w⟩) hj hc
  · exact Module.rank_lt_aleph0 ℂ _

end Eig

section Conjugate

open Langlands.LocalFactor Langlands.LocalFactor.CommonClosure
  Langlands.LocalFactor.CommonClosureSpectral Langlands.LocalFactor.CommonClosureWeilDeligne

/-- Precomposing with a norm-preserving automorphism does not change the joint eigenspaces
of a geometric Frobenius. -/
theorem eig_conjugatePair {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F)
    (c : weilSubgroup F E ≃* weilSubgroup F E)
    (hc : ∀ g, normCharacter F E (c g) = normCharacter F E g) (A : Pair.{u,v} F E)
    (Φ : GeometricFrobenius F E) (z : ℂ) :
    Module.finrank ℂ (eig (Endoscopy.LocalFactor.conjugatePair F E c hc A) (inertia F E)
      Φ.val z) = Module.finrank ℂ (eig A (inertia F E) Φ.val z) := by
  have hI (i : weilSubgroup F E) : c i ∈ inertia F E ↔ i ∈ inertia F E := by
    change baseDegree F E (c i) = 1 ↔ baseDegree F E i = 1
    rw [degree_eq_of_normCharacter_eq F E (hc i)]
  let Ψ : GeometricFrobenius F E := ⟨c Φ.val, (hc Φ.val).trans Φ.property⟩
  have hfix (v : A) : (∀ i ∈ inertia F E, A.representation (c i) v = v) ↔
      (∀ i ∈ inertia F E, A.representation i v = v) := by
    constructor
    · intro h i hi
      have := h (c.symm i) ((hI _).mp (by rwa [MulEquiv.apply_symm_apply]))
      rwa [MulEquiv.apply_symm_apply] at this
    · intro h i hi
      exact h (c i) ((hI i).mpr hi)
  have heq : eig (Endoscopy.LocalFactor.conjugatePair F E c hc A) (inertia F E) Φ.val z =
      eig A (inertia F E) Φ.val z := by
    ext v
    change (A.monodromy v = 0 ∧ (∀ i ∈ inertia F E, A.representation (c i) v = v) ∧
        A.representation (c Φ.val) v = z • v) ↔
      (A.monodromy v = 0 ∧ (∀ i ∈ inertia F E, A.representation i v = v) ∧
        A.representation Φ.val v = z • v)
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h2' := (hfix v).mp h2
      refine ⟨h1, h2', ?_⟩
      rw [representation_eq_of_coset A _ (frobenius_coset F E Ψ Φ) h2']
      exact h3
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, (hfix v).mpr h2, ?_⟩
      rw [representation_eq_of_coset A _ (frobenius_coset F E Φ Ψ) h2]
      exact h3
  rw [heq]
  rfl

/-- The spectral consequences of conjugate self-duality for a unitary pair with zero
monodromy: the Frobenius spectrum of the dual pair on inertia invariants lies on the unit
circle, is closed under inversion, and the eigenvalue `1` occurs with multiplicity the
dimension of the joint `1`-eigenspace of the pair. -/
theorem spectrum_of_conjugateSelfDual [DecidableEq ℂ] {p : ℕ} [Fact p.Prime]
    (F : PadicField.{u} p) (E : Extension F)
    (c : weilSubgroup F E ≃* weilSubgroup F E)
    (hc : ∀ g, normCharacter F E (c g) = normCharacter F E g) (B : Pair.{u,v} F E)
    (hBu : B.toFiniteRepresentation.IsUnitary) (hN : B.monodromy = 0)
    (f : WeilDeligneRepresentation.Equiv B
      (Endoscopy.LocalFactor.conjugatePair F E c hc B.dual))
    (Φ : GeometricFrobenius F E) :
    (∀ z ∈ (LocalFactor.WeilDeligne.kernelOperator B.dual (inertia F E) Φ.val).charpoly.roots,
        ‖z‖ = 1) ∧
      (LocalFactor.WeilDeligne.kernelOperator B.dual (inertia F E) Φ.val).charpoly.roots.map
          (·⁻¹) =
        (LocalFactor.WeilDeligne.kernelOperator B.dual (inertia F E) Φ.val).charpoly.roots ∧
      (LocalFactor.WeilDeligne.kernelOperator B.dual (inertia F E) Φ.val).charpoly.roots.count 1 =
        Module.finrank ℂ (eig B (inertia F E) Φ.val 1) := by
  set T := LocalFactor.WeilDeligne.kernelOperator B.dual (inertia F E) Φ.val with hTdef
  set Z := T.charpoly.roots with hZ
  have hAu : B.dual.toFiniteRepresentation.IsUnitary :=
    FiniteRepresentation.isUnitary_dual _ hBu
  obtain ⟨hT, hhT⟩ :=
    WeilDeligneRepresentation.isUnitary_inertiaKernelRepresentation B.dual (inertia F E) hAu
  have hss : T.IsSemisimple := isSemisimple_of_preserves hT T (hhT Φ.val)
  have hcount (z : ℂ) : Z.count z = Module.finrank ℂ (eig B.dual (inertia F E) Φ.val z) := by
    rw [hZ, count_roots_charpoly T hss z, hTdef, finrank_eigenspace_kernelOperator]
  have heq (z : ℂ) : Module.finrank ℂ (eig B (inertia F E) Φ.val z) =
      Module.finrank ℂ (eig B.dual (inertia F E) Φ.val z) :=
    (finrank_eig_eq_of_equiv f (inertia F E) Φ.val z).trans
      (eig_conjugatePair F E c hc B.dual Φ z)
  obtain ⟨hG, hhG⟩ := hBu
  have hle (z : ℂ) : Z.count z ≤ Z.count (starRingEnd ℂ z) := by
    rw [hcount, hcount, ← heq z]
    exact finrank_eig_le_dual B hG hhG hN (inertia F E) Φ.val z
  have hsymm (z : ℂ) : Z.count (starRingEnd ℂ z) = Z.count z := by
    apply le_antisymm _ (hle z)
    have := hle (starRingEnd ℂ z)
    rwa [Complex.conj_conj] at this
  have hunit (z : ℂ) (hz : z ∈ Z) : ‖z‖ = 1 := by
    apply norm_eq_one_of_hasEigenvalue hT T (hhT Φ.val)
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly]
    exact (Polynomial.mem_roots (LinearMap.charpoly_monic T).ne_zero).mp hz
  refine ⟨hunit, ?_, ?_⟩
  · have hmap : Z.map (·⁻¹) = Z.map (starRingEnd ℂ) :=
      Multiset.map_congr rfl fun z hz => Complex.inv_eq_conj (hunit z hz)
    rw [hmap]
    ext w
    have hinj : Function.Injective (starRingEnd ℂ) := (starRingEnd ℂ).injective
    rw [← Complex.conj_conj w, Multiset.count_map_eq_count' _ _ hinj, hsymm, Complex.conj_conj]
  · rw [hcount, heq]

end Conjugate

section SelfDual

variable {Γ : Type*} [Group Γ]

/-- Conjugate self-duality depends only on the automorphism of the data. -/
theorem isConjugateSelfDual_congr {D D' : ConjugationData Γ} {m : ℕ} {ρ : Γ →* ComplexGL m}
    (h : IsConjugateSelfDual D ρ) (hc : ∀ g, D'.c g = D.c g) : IsConjugateSelfDual D' ρ := by
  obtain ⟨A, hA⟩ := h
  exact ⟨A, fun g => by rw [hc]; exact hA g⟩

/-- The Kronecker product of the two matrices of conjugate self-duality is a matrix of conjugate
self-duality for the tensor product. -/
theorem isConjugateSelfDual_tensor {D : ConjugationData Γ} {m n : ℕ} {ρ : Γ →* ComplexGL m}
    {σ : Γ →* ComplexGL n} (hρ : IsConjugateSelfDual D ρ) (hσ : IsConjugateSelfDual D σ) :
    IsConjugateSelfDual D (tensorGL.comp (ρ.prod σ)) := by
  obtain ⟨X, hX⟩ := hρ
  obtain ⟨Y, hY⟩ := hσ
  refine ⟨tensorGL (X, Y), fun g => ?_⟩
  change tensorMatrix X.val Y.val * tensorMatrix (ρ g).val (σ g).val =
    Matrix.transpose ((tensorGL (ρ (D.c g), σ (D.c g)))⁻¹).val * tensorMatrix X.val Y.val
  rw [← map_inv, Prod.inv_mk]
  change _ = Matrix.transpose (tensorMatrix (ρ (D.c g))⁻¹.val (σ (D.c g))⁻¹.val) * _
  have ht : Matrix.transpose (tensorMatrix (ρ (D.c g))⁻¹.val (σ (D.c g))⁻¹.val) =
      tensorMatrix (Matrix.transpose (ρ (D.c g))⁻¹.val)
        (Matrix.transpose (σ (D.c g))⁻¹.val) := rfl
  rw [ht, ← tensorMatrix_mul, ← tensorMatrix_mul, hX, hY]

end SelfDual

section Schur

variable {W : Type*} [Group W] {m n : ℕ}

/-- The representation on column vectors given by a matrix-valued homomorphism. -/
abbrev matrixRep (r : W →* ComplexGL m) : Representation ℂ W (Fin m → ℂ) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp ((Units.coeHom _).comp r)

/-- Intertwining matrices from `r` to `s`. -/
def matrixHom (r : W →* ComplexGL m) (s : W →* ComplexGL n) :
    Submodule ℂ (Matrix (Fin n) (Fin m) ℂ) where
  carrier := {A | ∀ w, A * (r w).val = (s w).val * A}
  add_mem' := by
    intro A B hA hB w
    rw [Matrix.add_mul, Matrix.mul_add, hA w, hB w]
  zero_mem' := by
    intro w
    rw [Matrix.zero_mul, Matrix.mul_zero]
  smul_mem' := by
    intro c A hA w
    rw [Matrix.smul_mul, Matrix.mul_smul, hA w]

theorem mem_matrixHom {r : W →* ComplexGL m} {s : W →* ComplexGL n}
    {A : Matrix (Fin n) (Fin m) ℂ} :
    A ∈ matrixHom r s ↔ ∀ w, A * (r w).val = (s w).val * A := Iff.rfl

/-- Intertwining matrices are the intertwining maps of the column-vector representations. -/
def matrixHomEquiv (r : W →* ComplexGL m) (s : W →* ComplexGL n) :
    matrixHom r s ≃ₗ[ℂ] Representation.IntertwiningMap (matrixRep r) (matrixRep s) where
  toFun A := ⟨Matrix.toLin' A.val, fun w => by
    change Matrix.toLin' A.val ∘ₗ Matrix.toLin' (r w).val =
      Matrix.toLin' (s w).val ∘ₗ Matrix.toLin' A.val
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, A.property w]⟩
  invFun f := ⟨LinearMap.toMatrix' f.toLinearMap, fun w => by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
    exact f.isIntertwining' w⟩
  map_add' A B := Representation.IntertwiningMap.ext (map_add Matrix.toLin' A.val B.val)
  map_smul' c A := Representation.IntertwiningMap.ext (map_smul Matrix.toLin' c A.val)
  left_inv A := Subtype.ext (LinearMap.toMatrix'_toLin' _)
  right_inv f := Representation.IntertwiningMap.ext (Matrix.toLin'_toMatrix' _)

theorem matrixHomEquiv_apply (r : W →* ComplexGL m) (s : W →* ComplexGL n)
    (A : matrixHom r s) : (matrixHomEquiv r s A).toLinearMap = Matrix.toLin' A.val := rfl

/-- Schur's lemma, isomorphic case: for an irreducible `r` and `s ≅ r`, the intertwining
matrices form a line. -/
theorem finrank_matrixHom_of_iso (r : W →* ComplexGL m) (s : W →* ComplexGL n)
    (hr : (matrixRep r).IsIrreducible) (P : Matrix (Fin n) (Fin m) ℂ)
    (Q : Matrix (Fin m) (Fin n) ℂ) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hP : ∀ w, P * (r w).val = (s w).val * P) :
    Module.finrank ℂ (matrixHom r s) = 1 := by
  have hQ (w : W) : Q * (s w).val = (r w).val * Q := by
    calc Q * (s w).val = Q * (s w).val * (P * Q) := by rw [hPQ, Matrix.mul_one]
      _ = Q * ((s w).val * P) * Q := by simp only [Matrix.mul_assoc]
      _ = Q * (P * (r w).val) * Q := by rw [hP w]
      _ = (Q * P) * (r w).val * Q := by simp only [Matrix.mul_assoc]
      _ = (r w).val * Q := by rw [hQP, Matrix.one_mul]
  let e : matrixHom r r ≃ₗ[ℂ] matrixHom r s :=
    { toFun := fun X => ⟨P * X.val, fun w => by
        rw [Matrix.mul_assoc, X.property w, ← Matrix.mul_assoc, hP w, Matrix.mul_assoc]⟩
      invFun := fun Y => ⟨Q * Y.val, fun w => by
        rw [Matrix.mul_assoc, Y.property w, ← Matrix.mul_assoc, hQ w, Matrix.mul_assoc]⟩
      map_add' := fun X Y => Subtype.ext (Matrix.mul_add _ _ _)
      map_smul' := fun c X => Subtype.ext (Matrix.mul_smul _ _ _)
      left_inv := fun X => Subtype.ext (by
        change Q * (P * X.val) = X.val
        rw [← Matrix.mul_assoc, hQP, Matrix.one_mul])
      right_inv := fun Y => Subtype.ext (by
        change P * (Q * Y.val) = Y.val
        rw [← Matrix.mul_assoc, hPQ, Matrix.one_mul]) }
  rw [← e.finrank_eq, (matrixHomEquiv r r).finrank_eq]
  exact Representation.IsIrreducible.finrank_intertwiningMap_self (matrixRep r)

/-- Schur's lemma, non-isomorphic case: between irreducible `r` and `s` with no invertible
intertwining matrix, the only intertwining matrix is zero. -/
theorem finrank_matrixHom_of_not_iso (r : W →* ComplexGL m) (s : W →* ComplexGL n)
    (hr : (matrixRep r).IsIrreducible) (hs : (matrixRep s).IsIrreducible)
    (hno : ¬ ∃ (P : Matrix (Fin n) (Fin m) ℂ) (Q : Matrix (Fin m) (Fin n) ℂ),
      P * Q = 1 ∧ Q * P = 1 ∧ ∀ w, P * (r w).val = (s w).val * P) :
    Module.finrank ℂ (matrixHom r s) = 0 := by
  rw [Submodule.finrank_eq_zero, eq_bot_iff]
  intro A hA
  rw [Submodule.mem_bot]
  by_contra hne
  let f := matrixHomEquiv r s ⟨A, hA⟩
  have hf : f ≠ 0 := by
    intro h0
    apply hne
    have := congrArg Subtype.val ((matrixHomEquiv r s).symm_apply_apply ⟨A, hA⟩)
    change ((matrixHomEquiv r s).symm f).val = A at this
    rw [h0, map_zero] at this
    exact this.symm
  have hbij : Function.Bijective f := (Representation.IsIrreducible.bijective_or_eq_zero f).resolve_right hf
  let e := LinearEquiv.ofBijective f.toLinearMap hbij
  apply hno
  refine ⟨A, LinearMap.toMatrix' e.symm.toLinearMap, ?_, ?_, hA⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro x
    exact e.apply_symm_apply x
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro x
    exact e.symm_apply_apply x

end Schur

section TensorFixed

variable {m n : ℕ}

/-- The matrix of a vector in coordinates `Fin m × Fin n`, transposed so that the Kronecker
action becomes two-sided multiplication. -/
def vecMatrix : (Fin (m * n) → ℂ) ≃ₗ[ℂ] Matrix (Fin n) (Fin m) ℂ where
  toFun x := Matrix.of fun b a => x (finProdFinEquiv (a, b))
  invFun X i := X (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm i).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    funext i
    change x (finProdFinEquiv ((finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2)) = x i
    rw [Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv X := by
    ext b a
    change X (finProdFinEquiv.symm (finProdFinEquiv (a, b))).2
      (finProdFinEquiv.symm (finProdFinEquiv (a, b))).1 = X b a
    rw [Equiv.symm_apply_apply]

/-- A vector is fixed by `S ⊗ R` exactly when its matrix `X` satisfies `R X Sᵀ = X`. -/
theorem tensorMatrix_mulVec_eq_iff (S : Matrix (Fin m) (Fin m) ℂ) (R : Matrix (Fin n) (Fin n) ℂ)
    (x : Fin (m * n) → ℂ) :
    (tensorMatrix S R).mulVec x = x ↔ R * vecMatrix x * S.transpose = vecMatrix x := by
  have hv : x ∘ finProdFinEquiv = Matrix.vec (vecMatrix x) := rfl
  unfold tensorMatrix
  rw [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv,
    Equiv.symm_symm, hv, Matrix.kronecker_mulVec_vec]
  constructor
  · intro h
    rw [← Matrix.vec_inj, ← hv]
    conv_rhs => rw [← h]
    funext i
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
  · intro h
    rw [h, ← hv]
    funext i
    simp only [Function.comp_apply, Equiv.apply_symm_apply]

/-- Using a matrix of conjugate self-duality `A` for `Σ` against `S`, the equation
`R X Sᵀ = X` becomes the intertwining relation `R (X A) = (X A) Σ`. -/
theorem fixed_iff_intertwine (S T A : ComplexGL m)
    (hA : A.val * T.val = ((S⁻¹).val).transpose * A.val) (R : Matrix (Fin n) (Fin n) ℂ)
    (X : Matrix (Fin n) (Fin m) ℂ) :
    R * X * S.val.transpose = X ↔ R * (X * A.val) = X * A.val * T.val := by
  let M := ((S⁻¹).val).transpose * A.val
  let M' := (A⁻¹).val * S.val.transpose
  have hMM' : M * M' = 1 := by
    change ((S⁻¹).val).transpose * A.val * ((A⁻¹).val * S.val.transpose) = 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc A.val, Units.mul_inv, Matrix.one_mul,
      ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  have hcancel (P Q : Matrix (Fin n) (Fin m) ℂ) : P = Q ↔ P * M = Q * M := by
    refine ⟨fun h => by rw [h], fun h => ?_⟩
    calc P = P * M * M' := by rw [Matrix.mul_assoc, hMM', Matrix.mul_one]
      _ = Q * M * M' := by rw [h]
      _ = Q := by rw [Matrix.mul_assoc, hMM', Matrix.mul_one]
  rw [hcancel]
  have hl : R * X * S.val.transpose * M = R * (X * A.val) := by
    change R * X * S.val.transpose * (((S⁻¹).val).transpose * A.val) = _
    rw [Matrix.mul_assoc (R * X), ← Matrix.mul_assoc S.val.transpose, ← Matrix.transpose_mul,
      Units.inv_mul, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_assoc]
  have hr : X * M = X * A.val * T.val := by
    change X * (((S⁻¹).val).transpose * A.val) = _
    rw [← hA, Matrix.mul_assoc]
  rw [hl, hr]

end TensorFixed

section Geometric

open LocalKind Langlands.LocalFactor Langlands.LocalFactor.CommonClosure
  Langlands.LocalFactor.CommonClosureWeilDeligne

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F) {N : ℕ}

/-- A parameter trivial on the Deligne `SL₂` has zero monodromy. -/
theorem geometricPair_monodromy (τ : LRep nonarchimedean (weilSubgroup F E) N)
    (hτ : ∀ x : SL₂, τ.val (1, x) = 1) : (geometricPair.{u,v} F E τ).monodromy = 0 := by
  change wdCoordinates.{max u v} N (deligneMonodromy τ) = 0
  have h0 : deligneMonodromy τ = 0 := by
    ext i j
    change deriv (fun z => rootAction τ z i j) 0 = 0
    have hconst : (fun z => rootAction τ z i j) = fun _ => (1 : Matrix (Fin N) (Fin N) ℂ) i j := by
      funext z
      change (τ.val (1, deligneRoot z)).val i j = _
      rw [hτ]
      rfl
    rw [hconst, deriv_const]
  rw [h0, map_zero]

/-- For a parameter trivial on the Deligne `SL₂`, the geometric pair acts through the Weil
factor alone. -/
theorem geometricPair_representation (τ : LRep nonarchimedean (weilSubgroup F E) N)
    (hτ : ∀ x : SL₂, τ.val (1, x) = 1) (w : weilSubgroup F E)
    (x : parameterSpace.{max u v} N) :
    (geometricPair.{u,v} F E τ).representation w x =
      wdCoordinates.{max u v} N (τ.val (w, 1)).val x := by
  change wdCoordinates.{max u v} N (τ.val (w, (geometricNorm F E).diagonal w)).val x = _
  have hw : ((w, (geometricNorm F E).diagonal w) : weilSubgroup F E × SL₂) =
      (w, 1) * (1, (geometricNorm F E).diagonal w) := by
    rw [Prod.mk_mul_mk, mul_one, one_mul]
  rw [hw, map_mul, hτ, mul_one]

/-- A bounded parameter trivial on the Deligne `SL₂` gives a unitary geometric pair. -/
theorem geometricPair_isUnitary (τ : LRep nonarchimedean (weilSubgroup F E) N)
    (hτ : ∀ x : SL₂, τ.val (1, x) = 1) (ht : TemperedL τ) :
    (geometricPair.{u,v} F E τ).toFiniteRepresentation.IsUnitary := by
  obtain ⟨h, hh⟩ := exists_core_of_isCompact.{max u v} (τ.val.comp (MonoidHom.inl _ _)) ht
  refine ⟨h, fun w x y => ?_⟩
  have hwxy := hh w x y
  simp only [MonoidHom.comp_apply, MonoidHom.inl_apply] at hwxy
  rw [← geometricPair_representation F E τ hτ w x,
    ← geometricPair_representation F E τ hτ w y] at hwxy
  exact hwxy

/-- The spectral consequences of conjugate self-duality for the Weil spectrum of a bounded
parameter trivial on the Deligne `SL₂`. -/
theorem weilSpectrum_of_conjugateSelfDual [DecidableEq ℂ]
    (τ : LRep nonarchimedean (weilSubgroup F E) N)
    (hτ : ∀ x : SL₂, τ.val (1, x) = 1) (ht : TemperedL τ)
    (D : ConjugationData (weilSubgroup F E))
    (hc : ∀ g, normCharacter F E (D.c g) = normCharacter F E g)
    (hD : IsConjugateSelfDual (D.prodTrivial SL₂) τ.val) :
    (∀ z ∈ weilSpectrum.{u,v} F E τ, ‖z‖ = 1) ∧
      (weilSpectrum.{u,v} F E τ).map (·⁻¹) = weilSpectrum.{u,v} F E τ ∧
      (weilSpectrum.{u,v} F E τ).count 1 =
        Module.finrank ℂ (eig (geometricPair.{u,v} F E τ) (inertia F E)
          (parameterFrobenius F E).val 1) := by
  obtain ⟨B, hB⟩ := (conjugateDualityPairing _ _ _ _).mp hD
  obtain ⟨C⟩ := (invariantPairing_iff.{u,v} D τ).mp ⟨B, hB⟩
  exact spectrum_of_conjugateSelfDual F E D.c hc (geometricPair.{u,v} F E τ)
    (geometricPair_isUnitary F E τ hτ ht) (geometricPair_monodromy F E τ hτ)
    (C.toGeometricEquiv F E D.c hc τ) (parameterFrobenius F E)

/-- Every element of the Weil group is an integral power of the Frobenius modulo inertia. -/
theorem exists_zpow_mem_inertia (w : weilSubgroup F E) :
    ∃ n : ℤ, w * ((parameterFrobenius F E).val ^ n)⁻¹ ∈ inertia F E := by
  let K := E.asPadicField (p := p)
  refine ⟨Multiplicative.toAdd
    (Langlands.Weil.Local.localDegree K ((standaloneWeilEquiv F E).symm w)), ?_⟩
  rw [← standaloneWeilEquiv_symm_mem_inertia]
  have hΦ : (standaloneWeilEquiv F E).symm (parameterFrobenius F E).val =
      Langlands.Weil.Local.localGeometricFrobenius K :=
    (standaloneWeilEquiv F E).symm_apply_apply _
  change Langlands.Weil.Local.localDegree K _ = 1
  rw [map_mul, map_inv, map_zpow, hΦ, map_mul, map_inv, map_zpow,
    Langlands.Weil.Local.localGeometricFrobenius_degree,
    ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd, mul_inv_cancel]

/-- A vector fixed by inertia and by the Frobenius is fixed by the whole Weil group. -/
theorem representation_eq_self_of_fixed {ν : weilSubgroup F E →* ℂˣ}
    (B : WeilDeligneRepresentation ℂ (weilSubgroup F E) ν) {v : B}
    (hI : ∀ i ∈ inertia F E, B.representation i v = v)
    (hΦ : B.representation (parameterFrobenius F E).val v = v) (w : weilSubgroup F E) :
    B.representation w v = v := by
  obtain ⟨n, hn⟩ := exists_zpow_mem_inertia F E w
  rw [representation_eq_of_coset B (inertia F E) hn hI]
  clear hn
  have hinv : B.representation (parameterFrobenius F E).val⁻¹ v = v :=
    calc B.representation (parameterFrobenius F E).val⁻¹ v =
        B.representation (parameterFrobenius F E).val⁻¹
          (B.representation (parameterFrobenius F E).val v) := by rw [hΦ]
      _ = v := by
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  induction n with
  | zero => rw [zpow_zero, map_one, Module.End.one_apply]
  | succ k ih => rw [zpow_add_one, map_mul, Module.End.mul_apply, hΦ, ih]
  | pred k ih => rw [zpow_sub_one, map_mul, Module.End.mul_apply, hinv, ih]

/-- Given a matrix `A` with `A σ(w) = (σ'(w)⁻¹)ᵀ A`, the vectors of `σ' ⊗ ρ` fixed by inertia
and by the Frobenius correspond to the matrices intertwining `σ` with `ρ`. -/
theorem finrank_eig_one_tensor {h h' : ℕ}
    (σ' σ : LRep nonarchimedean (weilSubgroup F E) h)
    (ρ : LRep nonarchimedean (weilSubgroup F E) h') (A : ComplexGL h)
    (hA : ∀ w : weilSubgroup F E,
      A.val * (σ.val (w, 1)).val = ((σ'.val (w, 1))⁻¹).val.transpose * A.val)
    (hτ : ∀ x : SL₂, (tensorL σ' ρ).val (1, x) = 1) :
    Module.finrank ℂ (eig (geometricPair.{u,v} F E (tensorL σ' ρ)) (inertia F E)
        (parameterFrobenius F E).val 1) =
      Module.finrank ℂ (matrixHom (σ.val.comp (MonoidHom.inl (weilSubgroup F E) SL₂))
        (ρ.val.comp (MonoidHom.inl (weilSubgroup F E) SL₂))) := by
  let RA : Matrix (Fin h') (Fin h) ℂ ≃ₗ[ℂ] Matrix (Fin h') (Fin h) ℂ :=
    { toFun := fun X => X * A.val
      invFun := fun X => X * (A⁻¹).val
      map_add' := fun X Y => Matrix.add_mul X Y A.val
      map_smul' := fun c X => Matrix.smul_mul c X A.val
      left_inv := fun X => by
        change X * A.val * (A⁻¹).val = X
        rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      right_inv := fun X => by
        change X * (A⁻¹).val * A.val = X
        rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one] }
  let L : (geometricPair.{u,v} F E (tensorL σ' ρ)) ≃ₗ[ℂ] Matrix (Fin h') (Fin h) ℂ :=
    (ULift.moduleEquiv : parameterSpace.{max u v} (h * h') ≃ₗ[ℂ] (Fin (h * h') → ℂ)) ≪≫ₗ
      vecMatrix ≪≫ₗ RA
  have hL (v : geometricPair.{u,v} F E (tensorL σ' ρ)) :
      L v = vecMatrix (ULift.down v) * A.val := rfl
  have hfix (w : weilSubgroup F E) (v : geometricPair.{u,v} F E (tensorL σ' ρ)) :
      (geometricPair.{u,v} F E (tensorL σ' ρ)).representation w v = v ↔
        L v * (σ.val (w, 1)).val = (ρ.val (w, 1)).val * L v := by
    have hdown : (geometricPair.{u,v} F E (tensorL σ' ρ)).representation w v = v ↔
        (tensorMatrix (σ'.val (w, 1)).val (ρ.val (w, 1)).val).mulVec (ULift.down v) =
          ULift.down v := by
      rw [geometricPair_representation F E _ hτ w v]
      exact ⟨fun hv => congrArg ULift.down hv, fun hv => ULift.ext hv⟩
    rw [hdown, hL, tensorMatrix_mulVec_eq_iff,
      fixed_iff_intertwine (σ'.val (w, 1)) (σ.val (w, 1)) A (hA w), eq_comm]
  have hmem (v : geometricPair.{u,v} F E (tensorL σ' ρ)) :
      v ∈ eig (geometricPair.{u,v} F E (tensorL σ' ρ)) (inertia F E)
          (parameterFrobenius F E).val 1 ↔
        L v ∈ matrixHom (σ.val.comp (MonoidHom.inl (weilSubgroup F E) SL₂))
          (ρ.val.comp (MonoidHom.inl (weilSubgroup F E) SL₂)) := by
    rw [mem_eig, mem_matrixHom, geometricPair_monodromy F E _ hτ, one_smul]
    constructor
    · rintro ⟨-, hI, hΦ⟩ w
      exact (hfix w v).mp (representation_eq_self_of_fixed F E _ hI hΦ w)
    · intro hall
      exact ⟨rfl, fun i _ => (hfix i v).mpr (hall i), (hfix _ v).mpr (hall _)⟩
  have hmap : (eig (geometricPair.{u,v} F E (tensorL σ' ρ)) (inertia F E)
      (parameterFrobenius F E).val 1).map (L : _ →ₗ[ℂ] _) =
      matrixHom (σ.val.comp (MonoidHom.inl (weilSubgroup F E) SL₂))
        (ρ.val.comp (MonoidHom.inl (weilSubgroup F E) SL₂)) := by
    ext X
    rw [Submodule.mem_map_equiv, hmem, L.apply_symm_apply]
  rw [← hmap]
  exact (L.submoduleMap _).finrank_eq

/-- The Weil spectrum of `σ' ⊗ ρ`, for bounded conjugate-self-dual `σ'` and `ρ` trivial on the
Deligne `SL₂`, given a matrix `A` with `A σ(w) = (σ'(w)⁻¹)ᵀ A`: unit modulus, inversion symmetry,
and the multiplicity of `1` equal to the dimension of the intertwining matrices from `σ` to `ρ`. -/
theorem weilSpectrum_tensor [DecidableEq ℂ] {h h' : ℕ}
    (σ' σ : LRep nonarchimedean (weilSubgroup F E) h)
    (ρ : LRep nonarchimedean (weilSubgroup F E) h')
    (D : ConjugationData (weilSubgroup F E))
    (hc : ∀ g, normCharacter F E (D.c g) = normCharacter F E g)
    (hσ'1 : ∀ x : SL₂, σ'.val (1, x) = 1) (hρ1 : ∀ x : SL₂, ρ.val (1, x) = 1)
    (htσ' : TemperedL σ') (htρ : TemperedL ρ)
    (hσ' : IsConjugateSelfDual (D.prodTrivial SL₂) σ'.val)
    (hρ : IsConjugateSelfDual (D.prodTrivial SL₂) ρ.val) (A : ComplexGL h)
    (hA : ∀ w : weilSubgroup F E,
      A.val * (σ.val (w, 1)).val = ((σ'.val (w, 1))⁻¹).val.transpose * A.val) :
    (∀ z ∈ weilSpectrum.{u,v} F E (tensorL σ' ρ), ‖z‖ = 1) ∧
      (weilSpectrum.{u,v} F E (tensorL σ' ρ)).map (·⁻¹) =
        weilSpectrum.{u,v} F E (tensorL σ' ρ) ∧
      (weilSpectrum.{u,v} F E (tensorL σ' ρ)).count 1 =
        Module.finrank ℂ (matrixHom (σ.val.comp (MonoidHom.inl (weilSubgroup F E) SL₂))
          (ρ.val.comp (MonoidHom.inl (weilSubgroup F E) SL₂))) := by
  have hτ : ∀ x : SL₂, (tensorL σ' ρ).val (1, x) = 1 := by
    intro x
    change tensorGL (σ'.val (1, x), ρ.val (1, x)) = 1
    rw [hσ'1, hρ1]
    exact map_one tensorGL
  obtain ⟨h1, h2, h3⟩ := weilSpectrum_of_conjugateSelfDual F E (tensorL σ' ρ) hτ
    (tensorL_tempered htσ' htρ) D hc (isConjugateSelfDual_tensor hσ' hρ)
  exact ⟨h1, h2, h3.trans (finrank_eig_one_tensor F E σ' σ ρ A hA hτ)⟩

end Geometric

section Main

open LocalKind Langlands.LocalFactor Langlands.LocalFactor.CommonClosure

/-- The Weil spectrum of `ᶜσ ⊗ ρ` lies on the unit circle, is closed under inversion, and for
irreducible `σ` and `ρ` contains `1` once if `σ ≅ ρ` and not at all otherwise. -/
theorem weilSpectrumStatement_holds : WeilSpectrumStatement.{u,v} := by
  intro p _ F E lift h h' σ ρ hσ1 hρ1 htσ htρ hσ hρ
  classical
  have schur : ∀ n : ℕ,
      n = Module.finrank ℂ (matrixHom (σ.val.comp (MonoidHom.inl (weilSubgroup F E) SL₂))
        (ρ.val.comp (MonoidHom.inl (weilSubgroup F E) SL₂))) →
      (matrixObject (σ.val.comp (MonoidHom.inl (weilSubgroup F E) SL₂))).IsIrreducible →
      (matrixObject (ρ.val.comp (MonoidHom.inl (weilSubgroup F E) SL₂))).IsIrreducible →
      n = if (∃ (A : Matrix (Fin h') (Fin h) ℂ) (B : Matrix (Fin h) (Fin h') ℂ),
        A * B = 1 ∧ B * A = 1 ∧
          ∀ w : weilSubgroup F E, A * (σ.val (w, 1)).val = (ρ.val (w, 1)).val * A)
        then 1 else 0 := by
    rintro n rfl hirσ hirρ
    split_ifs with hiso
    · obtain ⟨P, Q, hPQ, hQP, hP⟩ := hiso
      exact finrank_matrixHom_of_iso _ _ hirσ P Q hPQ hQP hP
    · exact finrank_matrixHom_of_not_iso _ _ hirσ hirρ hiso
  cases lift with
  | none =>
    have hσ0 := hσ
    obtain ⟨A, hA⟩ := hσ0
    have hD : ∀ g, ((ConjugationData.untwisted (weilSubgroup F E)).prodTrivial SL₂).c g =
        (ConjugationData.untwisted (LSource nonarchimedean (weilSubgroup F E))).c g :=
      fun _ => rfl
    obtain ⟨h1, h2, h3⟩ := weilSpectrum_tensor F E σ σ ρ
      (ConjugationData.untwisted (weilSubgroup F E)) (fun _ => rfl) hσ1 hρ1 htσ htρ
      (isConjugateSelfDual_congr hσ hD) (isConjugateSelfDual_congr hρ hD) A
      (fun w => hA (w, 1))
    exact ⟨h1, h2, schur _ h3⟩
  | some s =>
    have hσ0 := hσ
    obtain ⟨A, hA⟩ := hσ0
    have hσ'1 : ∀ x : SL₂, (s.conjugateL σ).val (1, x) = 1 := by
      intro x
      change σ.val (s.action 1, x) = 1
      rw [map_one]
      exact hσ1 x
    have htσ' : TemperedL (s.conjugateL σ) := by
      change IsCompact (closure (Set.range (lWeil σ.val ∘ s.action)))
      rw [Set.range_comp, s.action.surjective.range_eq, Set.image_univ]
      exact htσ
    have hσ' : IsConjugateSelfDual (s.weilData.prodTrivial SL₂) (s.conjugateL σ).val :=
      ⟨A, fun g => hA (s.lData.c g)⟩
    obtain ⟨h1, h2, h3⟩ := weilSpectrum_tensor F E (s.conjugateL σ) σ ρ s.weilData
      s.norm_action hσ'1 hρ1 htσ' htρ hσ' hρ A (fun w => hA (w, 1))
    exact ⟨h1, h2, schur _ h3⟩

end Main

end Langlands.Endoscopy.Parameter.WeilSpectrumProof
