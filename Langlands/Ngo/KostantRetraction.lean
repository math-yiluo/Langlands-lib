import Langlands.Ngo.KostantSection
import Langlands.GroupScheme.Lie.VectorSchemeProof
import Langlands.GroupScheme.Lie.ScalarExtensionCoordinates
import Langlands.GroupScheme.Lie.ElementCentralizer

/-! # The Kostant section from the restriction of invariants to the slice

Let `v_1, …, v_n` be a basis of the centralizer `𝔷` of the raising vector `x⁺`, and let
`ξ_S = x⁻ + Σ X_i v_i` be the universal point of the slice `x⁻ + 𝔷` over the
polynomial ring `k[X_1, …, X_n]`. If evaluation at `ξ_S` maps the adjoint invariants
bijectively onto `k[X_1, …, X_n]`, then the characteristic map has a Kostant section,
and it is unique. -/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme

universe u

namespace Langlands.Ngo.Kostant

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G)

section Slice

variable {ι : Type} [Fintype ι] (v : ι → Additive (lieKernel G k))

/-- The point `x⁻ + Σ b_j v_j` over a test algebra, for vectors `v_j` defined over `k`. -/
def slicePoint (A : Type u) [CommRing A] [Algebra k A] (b : ι → A) :
    Additive (lieKernel G A) :=
  lieKernelMapLinear G (Algebra.ofId k A) (principalMinus p) +
    ∑ j, b j • lieKernelMapLinear G (Algebra.ofId k A) (v j)

/-- Change of coefficients along an algebra map sends slice points to slice points. -/
theorem map_slicePoint {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (f : A →ₐ[k] B) (b : ι → A) :
    lieKernelMapLinear G f (slicePoint p v A b) = slicePoint p v B (fun j => f (b j)) := by
  simp only [slicePoint, map_add, map_sum, map_smulₛₗ, Lie.lieKernelMapLinear_base]
  rfl

/-- Every slice point is the image of the universal slice point under `X_j ↦ b_j`. -/
theorem aeval_slicePoint {A : Type u} [CommRing A] [Algebra k A] (b : ι → A) :
    lieKernelMapLinear G (MvPolynomial.aeval b) (slicePoint p v (MvPolynomial ι k) MvPolynomial.X) =
      slicePoint p v A b := by
  rw [map_slicePoint]
  simp only [MvPolynomial.aeval_X]

/-- Evaluation at a slice point factors through the universal slice point. -/
theorem evaluation_slicePoint {A : Type u} [CommRing A] [Algebra k A] (b : ι → A) :
    Lie.evaluation G A (slicePoint p v A b) = (MvPolynomial.aeval b).comp
      (Lie.evaluation G (MvPolynomial ι k) (slicePoint p v (MvPolynomial ι k) MvPolynomial.X)) := by
  rw [← aeval_slicePoint p v b]
  exact Lie.evaluation_naturality G _ _

end Slice

/-- For a basis `v` of the centralizer of `x⁺`, the slice points over `A` are exactly
the points `x⁻ + Σ b_j v_j` with coefficients `b_j ∈ A`. -/
theorem inKostantSlice_iff {ι : Type} [Fintype ι] (v : Module.Basis ι k (principalCentralizer p))
    {A : Type u} [CommRing A] [Algebra k A] (ξ : Additive (lieKernel G A)) :
    InKostantSlice p ξ ↔
      ∃ b : ι → A, ξ = slicePoint p (fun j => (v j : Additive (lieKernel G k))) A b := by
  let base := lieKernelMapLinear G (Algebra.ofId k A)
  have hspan : Submodule.span A (base '' (principalCentralizer p : Set _)) =
      Submodule.span A (Set.range fun j => base (v j)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨y, hy, rfl⟩
      have hy' : y = ∑ j, v.repr ⟨y, hy⟩ j • (v j : Additive (lieKernel G k)) := by
        conv_lhs => rw [show y = ((⟨y, hy⟩ : principalCentralizer p) : _) from rfl,
          ← v.sum_repr ⟨y, hy⟩]
        simp only [Submodule.coe_sum, Submodule.coe_smul]
      rw [hy', map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [map_smulₛₗ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨v j, (v j).2, rfl⟩
  unfold InKostantSlice
  change ξ - base (principalMinus p) ∈ Submodule.span A (base '' _) ↔ _
  rw [hspan, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, ?_⟩
    change ξ = base (principalMinus p) + ∑ j, b j • base (v j)
    rw [hb]
    abel
  · rintro ⟨b, rfl⟩
    refine ⟨b, ?_⟩
    change _ = base (principalMinus p) + ∑ j, b j • base (v j) - base (principalMinus p)
    abel

/-- Morphisms of relative spectra of algebras determine the algebra maps. -/
theorem algSpec_map_injective {A B : Type u} [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] {f g : A →ₐ[k] B}
    (h : (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom f).op =
      (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom g).op) : f = g := by
  have h1 := algSpec.fullyFaithful.map_injective h
  have h2 := Quiver.Hom.op_inj h1
  exact congrArg CommAlgCat.Hom.hom h2

/-- On the point of the Lie scheme given by `ξ`, the characteristic map defined by `e`
is the spectrum of evaluation at `ξ` on the transported invariants. -/
theorem vectorPoints_comp_characteristicMapOf
    (e : adjointInvariants G ≃ₐ[k] toralInvariants k p.rootDatum)
    {A : Type u} [CommRing A] [Algebra k A] (ξ : Additive (lieKernel G A)) :
    Lie.vectorPoints G A ξ ≫ characteristicMapOf p e =
      (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom
        ((Lie.evaluation G A ξ).comp ((adjointInvariants G).val.comp e.symm.toAlgHom))).op := by
  change (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (Lie.evaluation G A ξ)).op ≫
    (algSpec (CommRingCat.of k)).map _ = _
  rw [← Functor.map_comp]
  rfl

/-- Change of coefficients along a composite, in additive notation. -/
theorem lieKernelMapLinear_comp' {A B D : Type u} [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] [CommRing D] [Algebra k D] (f : A →ₐ[k] B) (g : B →ₐ[k] D)
    (x : Additive (lieKernel G A)) :
    lieKernelMapLinear G (g.comp f) x = lieKernelMapLinear G g (lieKernelMapLinear G f x) :=
  congrArg Additive.ofMul (lieKernelMap_comp G f g x.toMul)

/-- Evaluation is natural in the coefficient algebra. -/
theorem evaluation_lieKernelMapLinear {A B : Type u} [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] (f : A →ₐ[k] B) (x : Additive (lieKernel G A)) :
    Lie.evaluation G B (lieKernelMapLinear G f x) = f.comp (Lie.evaluation G A x) :=
  Lie.evaluation_naturality G f x

/-- An algebra endomorphism inducing the identity of the relative spectrum is the identity. -/
theorem algHom_eq_id_of_algSpec {A : Type u} [CommRing A] [Algebra k A] {f : A →ₐ[k] A}
    (h : (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom f).op = 𝟙 _) :
    f = AlgHom.id k A := by
  apply algSpec_map_injective (k := k)
  rw [h, show CommAlgCat.ofHom (AlgHom.id k A) = 𝟙 (CommAlgCat.of k A) from rfl, op_id]
  exact ((algSpec (CommRingCat.of k)).map_id _).symm

/-- Let `v` be a basis of the centralizer, `ξ_S` the universal slice point over
`k[X]`, `j : C → k[𝔤]` an algebra map from the Weyl invariants `C`, and `c` a family
in `C`, such that `X ↦ c` followed by evaluation at `ξ_S` after `j` is the identity of
`k[X]`. Then every slice point `x⁻ + Σ b_i v_i` over a test algebra `A` is the image
of `x⁻ + Σ c_i v_i` under the map `C → A` given by evaluation at it after `j`. -/
theorem slicePoint_fixed {n : ℕ}
    (v : Module.Basis (Fin n) k (principalCentralizer p))
    (j : toralInvariants k p.rootDatum →ₐ[k] Lie.functionAlgebra G)
    (c : Fin n → toralInvariants k p.rootDatum)
    (hψτ : ((Lie.evaluation G (MvPolynomial (Fin n) k)
      (slicePoint p (fun i => (v i : Additive (lieKernel G k))) (MvPolynomial (Fin n) k)
        MvPolynomial.X)).comp j).comp (MvPolynomial.aeval c) = AlgHom.id k _)
    {A : Type u} [CommRing A] [Algebra k A] (b : Fin n → A) :
    lieKernelMapLinear G ((Lie.evaluation G A
      (slicePoint p (fun i => (v i : Additive (lieKernel G k))) A b)).comp j)
      (slicePoint p (fun i => (v i : Additive (lieKernel G k)))
        (toralInvariants k p.rootDatum) c) =
      slicePoint p (fun i => (v i : Additive (lieKernel G k))) A b := by
  have step1 := (congrArg (fun φ => AlgHom.comp φ j) (evaluation_slicePoint p
      (fun i => (v i : Additive (lieKernel G k))) b)).trans (AlgHom.comp_assoc _ _ _)
  have step2 := (AlgHom.comp_assoc _ _ _).trans ((congrArg (fun φ => AlgHom.comp
      (MvPolynomial.aeval b) φ) hψτ).trans (AlgHom.comp_id _))
  calc _ = lieKernelMapLinear G _ (lieKernelMapLinear G (MvPolynomial.aeval c) _) :=
        congrArg₂ (fun φ x => lieKernelMapLinear G φ x) step1
          (aeval_slicePoint p (fun i => (v i : Additive (lieKernel G k))) c).symm
    _ = lieKernelMapLinear G _ _ := (lieKernelMapLinear_comp' _ _ _).symm
    _ = lieKernelMapLinear G (MvPolynomial.aeval b) _ :=
        congrArg (fun φ => lieKernelMapLinear G φ _) step2
    _ = _ := aeval_slicePoint p (fun i => (v i : Additive (lieKernel G k))) b

/-- With the data of `slicePoint_fixed`, a point over a test algebra lies in the
slice exactly when it is the image of `x⁻ + Σ c_i v_i` under evaluation at it after `j`. -/
theorem inKostantSlice_iff_of_coordinates {n : ℕ}
    (v : Module.Basis (Fin n) k (principalCentralizer p))
    (j : toralInvariants k p.rootDatum →ₐ[k] Lie.functionAlgebra G)
    (c : Fin n → toralInvariants k p.rootDatum)
    (hψτ : ((Lie.evaluation G (MvPolynomial (Fin n) k)
      (slicePoint p (fun i => (v i : Additive (lieKernel G k))) (MvPolynomial (Fin n) k)
        MvPolynomial.X)).comp j).comp (MvPolynomial.aeval c) = AlgHom.id k _)
    {A : Type u} [CommRing A] [Algebra k A] (ξ : Additive (lieKernel G A)) :
    InKostantSlice p ξ ↔ lieKernelMapLinear G ((Lie.evaluation G A ξ).comp j)
      (slicePoint p (fun i => (v i : Additive (lieKernel G k)))
        (toralInvariants k p.rootDatum) c) = ξ := by
  constructor
  · intro hξ
    refine ((inKostantSlice_iff p v ξ).mp hξ).elim fun b hb => ?_
    rw [hb]
    exact slicePoint_fixed p v j c hψτ b
  · intro hξ
    rw [← hξ, map_slicePoint]
    exact (inKostantSlice_iff p v _).mpr ⟨_, rfl⟩

/-- A slice point `x⁻ + Σ c_i v_i` over the Weyl invariants defines the Kostant
section when evaluation at it inverts the restriction isomorphism on invariants and
`X ↦ c` is a left inverse of restricting invariants to the universal slice point. -/
theorem isKostantSection_of_coordinates
    (e : adjointInvariants G ≃ₐ[k] toralInvariants k p.rootDatum) {n : ℕ}
    (v : Module.Basis (Fin n) k (principalCentralizer p))
    (c : Fin n → toralInvariants k p.rootDatum)
    (hid : (Lie.evaluation G _ (slicePoint p (fun i => (v i : Additive (lieKernel G k)))
      (toralInvariants k p.rootDatum) c)).comp
        ((adjointInvariants G).val.comp e.symm.toAlgHom) = AlgHom.id k _)
    (hψτ : ((Lie.evaluation G (MvPolynomial (Fin n) k)
      (slicePoint p (fun i => (v i : Additive (lieKernel G k))) (MvPolynomial (Fin n) k)
        MvPolynomial.X)).comp ((adjointInvariants G).val.comp e.symm.toAlgHom)).comp
          (MvPolynomial.aeval c) = AlgHom.id k _) :
    IsKostantSection p (characteristicMapOf p e) (Lie.vectorPoints G _
      (slicePoint p (fun i => (v i : Additive (lieKernel G k)))
        (toralInvariants k p.rootDatum) c)) := by
  have hε : Lie.vectorPoints G _ (slicePoint p (fun i => (v i : Additive (lieKernel G k)))
      (toralInvariants k p.rootDatum) c) ≫ characteristicMapOf p e = 𝟙 _ :=
    (vectorPoints_comp_characteristicMapOf p e _).trans
      ((congrArg (fun f => (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom f).op) hid).trans
        ((algSpec (CommRingCat.of k)).map_id _))
  refine ⟨hε, fun A _ _ ξ => ?_⟩
  have h1 : (Lie.vectorPoints G A ξ ≫ characteristicMapOf p e) ≫
      Lie.vectorPoints G _ (slicePoint p (fun i => (v i : Additive (lieKernel G k)))
        (toralInvariants k p.rootDatum) c) =
      Lie.vectorPoints G A (lieKernelMapLinear G ((Lie.evaluation G A ξ).comp
        ((adjointInvariants G).val.comp e.symm.toAlgHom))
        (slicePoint p (fun i => (v i : Additive (lieKernel G k)))
          (toralInvariants k p.rootDatum) c)) :=
    (congrArg (fun f => f ≫ Lie.vectorPoints G _ _)
      (vectorPoints_comp_characteristicMapOf p e ξ)).trans
      (Lie.vectorPoints_naturality G _ _).symm
  refine (inKostantSlice_iff_of_coordinates p v _ c hψτ ξ).trans ⟨fun h => ?_, fun h => ?_⟩
  · exact h1.trans (congrArg (Lie.vectorPoints G A) h)
  · exact (Lie.vectorPoints G A).injective (h1.symm.trans h)

/-- For a bijective algebra map `ψ : C → k[X_1, …, X_n]`, the algebra map
`k[X_1, …, X_n] → C` sending `X_i` to `ψ⁻¹(X_i)` is a right inverse of `ψ`. -/
theorem comp_aeval_symm_X {C : Type u} [CommRing C] [Algebra k C] {n : ℕ}
    (ψ : C →ₐ[k] MvPolynomial (Fin n) k) (hψ : Function.Bijective ψ) :
    ψ.comp (MvPolynomial.aeval fun i => (Equiv.ofBijective ψ hψ).symm (MvPolynomial.X i)) =
      AlgHom.id k _ :=
  MvPolynomial.algHom_ext fun i =>
    (congrArg ψ (MvPolynomial.aeval_X _ i)).trans
      (Equiv.ofBijective_apply_symm_apply ψ hψ (MvPolynomial.X i))

/-- With the notation of `comp_aeval_symm_X`, the map `X_i ↦ ψ⁻¹(X_i)` is also a left
inverse of `ψ`. -/
theorem aeval_symm_X_comp {C : Type u} [CommRing C] [Algebra k C] {n : ℕ}
    (ψ : C →ₐ[k] MvPolynomial (Fin n) k) (hψ : Function.Bijective ψ) :
    (MvPolynomial.aeval fun i => (Equiv.ofBijective ψ hψ).symm (MvPolynomial.X i)).comp ψ =
      AlgHom.id k C :=
  AlgHom.ext fun x => hψ.1 (DFunLike.congr_fun (comp_aeval_symm_X ψ hψ) (ψ x))

/-- If restricting the adjoint invariants, transported to the Weyl invariants by `e`,
to the universal slice point `x⁻ + Σ X_i v_i` is bijective, then the characteristic map
defined by `e` has a unique Kostant section. -/
theorem existsUnique_isKostantSection_of_slice_bijective
    (e : adjointInvariants G ≃ₐ[k] toralInvariants k p.rootDatum) {n : ℕ}
    (v : Module.Basis (Fin n) k (principalCentralizer p))
    (hψ : Function.Bijective ((Lie.evaluation G (MvPolynomial (Fin n) k)
      (slicePoint p (fun i => (v i : Additive (lieKernel G k))) (MvPolynomial (Fin n) k)
        MvPolynomial.X)).comp ((adjointInvariants G).val.comp e.symm.toAlgHom))) :
    ∃! ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G,
      IsKostantSection p (characteristicMapOf p e) ε := by
  have hψτ := comp_aeval_symm_X _ hψ
  have hid := (congrArg (fun φ => AlgHom.comp φ ((adjointInvariants G).val.comp
      e.symm.toAlgHom)) (evaluation_slicePoint p (fun i => (v i : Additive (lieKernel G k)))
        fun i => (Equiv.ofBijective _ hψ).symm (MvPolynomial.X i))).trans
    ((AlgHom.comp_assoc _ _ _).trans (aeval_symm_X_comp _ hψ))
  exact ⟨_, isKostantSection_of_coordinates p e v _ hid hψτ, fun ε hε =>
    hε.unique (isKostantSection_of_coordinates p e v _ hid hψτ)⟩

/-- Kostant's theorem in the form used to build the section: if evaluation at the
universal slice point `x⁻ + Σ X_i b_i`, for a basis `b` of the centralizer of `x⁺`
indexed by the rank, maps the adjoint invariants bijectively onto the polynomial ring,
then every characteristic map has a unique Kostant section. -/
theorem existsUnique_isKostantSection_of_bijective
    (b : Module.Basis (Fin (Module.finrank ℤ (characterLattice p.torus))) k
      (principalCentralizer p))
    (hb : Function.Bijective ((Lie.evaluation G
      (MvPolynomial (Fin (Module.finrank ℤ (characterLattice p.torus))) k)
      (lieKernelMapLinear G (Algebra.ofId k _) (principalMinus p) +
        ∑ i, (MvPolynomial.X i : MvPolynomial (Fin (Module.finrank ℤ
          (characterLattice p.torus))) k) • lieKernelMapLinear G (Algebra.ofId k _) (b i).val)).comp
          (adjointInvariants G).val))
    {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum} (hχ : IsCharacteristicMap p χ) :
    ∃! ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G, IsKostantSection p χ ε := by
  refine hχ.elim fun e he => ?_
  have hψ : Function.Bijective ((Lie.evaluation G
      (MvPolynomial (Fin (Module.finrank ℤ (characterLattice p.torus))) k)
      (slicePoint p (fun i => (b i : Additive (lieKernel G k)))
        (MvPolynomial (Fin (Module.finrank ℤ (characterLattice p.torus))) k)
          MvPolynomial.X)).comp ((adjointInvariants G).val.comp e.symm.toAlgHom)) :=
    hb.comp e.symm.bijective
  exact he.2 ▸ existsUnique_isKostantSection_of_slice_bijective p e b hψ

end Langlands.Ngo.Kostant
