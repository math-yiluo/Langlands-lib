import Langlands.Endoscopy.LocalDuality.NormalizerCocycleLift
import Langlands.GaloisCohomology.Local.FiniteLevelCoboundary
import Langlands.GroupScheme.Reductive.RootDatumWeylLift
import Langlands.GroupScheme.Rational.TensorTorusPoints
import Langlands.Geometry.Building.RootDatumValuationGaloisAction
import Langlands.Geometry.Building.UnramifiedTwistedChamberThroughFixedPointReduction
import Langlands.GroupScheme.Rational.TorusTransporterWeylCocycle
import Langlands.GroupScheme.Torus.WeilProductRestrictionFactorization
import Langlands.GroupScheme.AlgebraicFundamentalGroupConjugatorExistence
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeForwardProof
import Langlands.GroupScheme.Reductive.AlgebraicExtensionAscent
import Langlands.GroupScheme.Absolute.CocharacterAveraging
import Langlands.GroupScheme.Torus.SplitCoverCocycleVanishing

/-! # Lifting elliptic Weyl cocycles to normalizer cocycles: proof -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct MonoidalCategory

namespace Langlands.Endoscopy.LocalDuality.NormalizerCocycleLift

open GroupScheme GroupScheme.GaloisPointComparison GroupScheme.TensorTorusPoints
open Langlands.ClassFieldTheory.Local (unitsRepresentation)

section GroupAlgebra

variable {Γ G A : Type*} [Group Γ] [Group G] [AddCommGroup A] {j : A → G} {r : Γ → G ≃* G}
  {m : Γ → G} {act : Γ → A → A} {c : Γ × Γ → A}

/-- Let `j : A → G` be an injective homomorphism from an abelian group, `r` an action of `Γ` on
`G`, and `m : Γ → G` such that conjugation by `m σ` after `r σ` preserves `j(A)`, acting there
by `act σ`. If `j (c (σ, τ)) = m σ · r σ (m τ) · m (σ τ)⁻¹`, then `c` is a 2-cocycle. -/
theorem defect_cocycle (hj : ∀ a b, j (a + b) = j a * j b) (hinj : Function.Injective j)
    (hr : ∀ σ τ x, r (σ * τ) x = r σ (r τ x))
    (hact : ∀ σ a, m σ * r σ (j a) * (m σ)⁻¹ = j (act σ a))
    (hc : ∀ σ τ, j (c (σ, τ)) = m σ * r σ (m τ) * (m (σ * τ))⁻¹) (σ τ υ : Γ) :
    c (σ * τ, υ) + c (σ, τ) = act σ (c (τ, υ)) + c (σ, τ * υ) := by
  apply hinj
  rw [add_comm (c (σ * τ, υ)), hj, hj, ← hact, hc, hc, hc, hc, hr, mul_assoc σ τ υ]
  simp only [map_mul, map_inv]
  group

/-- In the situation of `defect_cocycle`, if `c` is the coboundary of `f`, then
`σ ↦ j (-f σ) · m σ` satisfies the cocycle identity for the action `r`. -/
theorem mul_defect_coboundary (hj : ∀ a b, j (a + b) = j a * j b)
    (hact : ∀ σ a, m σ * r σ (j a) * (m σ)⁻¹ = j (act σ a))
    (hc : ∀ σ τ, j (c (σ, τ)) = m σ * r σ (m τ) * (m (σ * τ))⁻¹)
    (hneg : ∀ σ a, act σ (-a) = -act σ a) {f : Γ → A}
    (hf : ∀ σ τ, c (σ, τ) = act σ (f τ) - f (σ * τ) + f σ) (σ τ : Γ) :
    j (-f (σ * τ)) * m (σ * τ) = j (-f σ) * m σ * r σ (j (-f τ) * m τ) := by
  have h3 : -f (σ * τ) = -f σ + act σ (-f τ) + c (σ, τ) := by rw [hf, hneg]; abel
  rw [h3, hj, hj, ← hact, hc, map_mul]
  group

end GroupAlgebra

section Twist

variable {Γ : Type*} [Group Γ] {J M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {Q : RootPairing J ℤ M N}

/-- For a family `g` of automorphisms of a root pairing that is multiplicative in `σ`, the
coweight maps of `g σ⁻¹` form a representation on coweights. -/
def twistRepresentation (g : Γ → Q.Aut) (hg : ∀ σ τ, g (σ * τ) = g σ * g τ) :
    Representation (ULift.{u} ℤ) Γ N where
  toFun σ := ((g σ⁻¹).coweightEquiv : N →ₗ[ℤ] N).restrictScalars (ULift.{u} ℤ)
  map_one' := by
    have h1 : g 1 = 1 := (mul_eq_left (a := g 1)).1 (by rw [← hg, mul_one])
    apply LinearMap.ext
    intro ν
    simp only [inv_one, h1]
    rfl
  map_mul' σ τ := by
    apply LinearMap.ext
    intro ν
    simp only [mul_inv_rev, hg, RootPairing.Equiv.mul_eq_comp,
      RootPairing.Equiv.coweightEquiv_comp_toLin]
    rfl

theorem twistRepresentation_apply (g : Γ → Q.Aut) (hg : ∀ σ τ, g (σ * τ) = g σ * g τ)
    (σ : Γ) (ν : N) : twistRepresentation.{u} g hg σ ν = (g σ⁻¹).coweightEquiv ν := rfl

theorem coweightEquiv_mul_apply (a c : Q.Aut) (ν : N) :
    (a * c).coweightEquiv ν = c.coweightEquiv (a.coweightEquiv ν) := by
  rw [RootPairing.Equiv.mul_eq_comp, RootPairing.Equiv.coweightEquiv_comp_toLin]
  rfl

end Twist

section Galois

variable (F K : Type u) [Field F] [Field K] [Algebra F K]

/-- The fixing subgroup of a finite subextension of a Galois extension contains the fixing
subgroup of a finite Galois subextension. -/
theorem exists_finiteGalois_le [IsGalois F K] (E : IntermediateField F K) [FiniteDimensional F E] :
    ∃ L : FiniteGaloisIntermediateField F K,
      L.toIntermediateField.fixingSubgroup ≤ E.fixingSubgroup := by
  have h : (E.fixingSubgroup : Set (K ≃ₐ[F] K)) ∈ nhds 1 :=
    E.fixingSubgroup_isOpen.mem_nhds (one_mem _)
  rw [InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois] at h
  obtain ⟨L, hL⟩ := h
  exact ⟨L, hL⟩

/-- The Galois action on the cocharacters of a torus over a separable closure is trivial on
the fixing subgroup of a finite Galois subextension. -/
theorem exists_finiteGalois_torusAction_eq [IsSepClosure F K]
    (U : CommGroupScheme (Spec (CommRingCat.of F))) (hU : IsTorus U.toGrp) :
    ∃ L : FiniteGaloisIntermediateField F K, ∀ g ∈ L.toIntermediateField.fixingSubgroup,
      ∀ ν, torusAction F K U g ν = ν := by
  obtain ⟨K', _, _, _, _, hsplit⟩ := torusFiniteGaloisSplitting F U.toGrp hU
  have : IsSepClosed K := IsSepClosure.sep_closed F
  let φ : K' →ₐ[F] K := IsSepClosed.lift
  let e : K' ≃ₐ[F] φ.fieldRange := AlgEquiv.ofInjectiveField φ
  have : FiniteDimensional F φ.fieldRange := LinearEquiv.finiteDimensional e.toLinearEquiv
  have hB : IsSplitTorus
      ((CommGroupScheme.baseChange (algebraBaseMap F φ.fieldRange)).obj U).toGrp := by
    let c : Spec (CommRingCat.of φ.fieldRange) ⟶ Spec (CommRingCat.of K') :=
      Spec.map (CommRingCat.ofHom e.toRingHom)
    have hc : c ≫ Spec.map (CommRingCat.ofHom (algebraMap F K')) =
        algebraBaseMap F φ.fieldRange := by
      simp only [c, algebraBaseMap, ← Spec.map_comp]
      congr 1
      ext x
      exact congrArg Subtype.val (e.commutes x)
    rw [← hc]
    exact IsSplitTorus.of_iso
      (GroupScheme.baseChangeCompIso (Spec.map (CommRingCat.ofHom (algebraMap F K'))) c U.toGrp)
      (hsplit.baseChange c)
  obtain ⟨L, hL⟩ := exists_finiteGalois_le F K φ.fieldRange
  have hT := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := K) U hU
  refine ⟨L, fun g hg ν => ?_⟩
  apply hT.isPerfPair_latticePairing.bijective_right.injective
  apply LinearMap.ext
  intro χ
  rw [LinearMap.flip_apply, LinearMap.flip_apply, latticePairing_galoisRepresentation_right,
    WeilProductRestriction.galoisRepresentation_eq_self_of_mem_fixingSubgroup U _ hB
      (inv_mem (hL hg))]

variable {F K} {U : CommGroupScheme (Spec (CommRingCat.of F))}

/-- The Galois action on cocharacters intertwines an automorphism of `U_K` with its Galois
transport. -/
theorem torusAction_comp_torusAutGaloisTransport (σ : K ≃ₐ[F] K)
    (θ : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj U ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj U)
    (ν : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj U)) :
    torusAction F K U σ ν ≫ (torusAutGaloisTransport F K σ θ).hom =
      torusAction F K U σ (ν ≫ θ.hom) :=
  cocharacterLattice.transport_descentPostcomp (algebraBaseMap F K) (galoisBaseMap F K σ)
    (galoisBaseMap_over F K σ) U θ ν

end Galois

section Tensor

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- The action of `σ` on `K^× ⊗ X` for the tensor product of representations is the tensor
product of the two actions. -/
theorem tensor_ρ_apply {X : Type u} [AddCommGroup X] [Module (ULift.{u} ℤ) X]
    (ψ : Representation (ULift.{u} ℤ) (K ≃ₐ[F] K) X) (σ : K ≃ₐ[F] K)
    (a : TensorProduct (ULift.{u} ℤ) (unitsRepresentation F K).V X) :
    (unitsRepresentation F K ⊗ Rep.of ψ).ρ σ a =
      TensorProduct.map ((unitsRepresentation F K).ρ σ) (ψ σ) a := by
  induction a using TensorProduct.inductionOn with
  | tmul x ν => rfl
  | add v w hv hw => rw [map_add, map_add, hv, hw]


variable {X : Type u} [AddCommGroup X] [Module (ULift.{u} ℤ) X]

/-- The action of `σ` on `K^× ⊗ X`, through its action on `K^×` and the representation `ψ`. -/
def tensorAction (ψ : Representation (ULift.{u} ℤ) (K ≃ₐ[F] K) X) (σ : K ≃ₐ[F] K) :
    Additive Kˣ ⊗[ULift.{u} ℤ] X →ₗ[ULift.{u} ℤ] Additive Kˣ ⊗[ULift.{u} ℤ] X :=
  TensorProduct.map ((unitsRepresentation F K).ρ σ) (ψ σ)

/-- `exists_coboundary_of_finiteLevel`, with the action on `K^× ⊗ X` written through
`tensorAction`. -/
theorem exists_coboundary_tensor [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsSepClosure F K] [Module.Free (ULift.{u} ℤ) X]
    (ψ : Representation (ULift.{u} ℤ) (K ≃ₐ[F] K) X)
    (L₀ : FiniteGaloisIntermediateField F K)
    (hψ : ∀ n ∈ L₀.toIntermediateField.fixingSubgroup, ψ n = 1)
    (hell : ∀ x : X, (∀ σ, ψ σ x = x) → x = 0)
    (c : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) → Additive Kˣ ⊗[ULift.{u} ℤ] X)
    (hc : ∀ σ τ υ, c (σ * τ, υ) + c (σ, τ) = tensorAction ψ σ (c (τ, υ)) + c (σ, τ * υ))
    (hfin : ∀ σ τ, ∀ n ∈ L₀.toIntermediateField.fixingSubgroup,
      c (σ * n, τ) = c (σ, τ) ∧ c (σ, τ * n) = c (σ, τ)) :
    ∃ (L : FiniteGaloisIntermediateField F K) (f : (K ≃ₐ[F] K) → Additive Kˣ ⊗[ULift.{u} ℤ] X),
      (∀ σ, ∀ n ∈ L.toIntermediateField.fixingSubgroup, f (σ * n) = f σ) ∧
      ∀ σ τ, c (σ, τ) = tensorAction ψ σ (f τ) - f (σ * τ) + f σ := by
  obtain ⟨L, f, hfL, hf⟩ := GaloisCohomology.Local.exists_coboundary_of_finiteLevel ψ L₀ hψ hell c
    (fun σ τ υ => by rw [tensor_ρ_apply]; exact hc σ τ υ) hfin
  exact ⟨L, f, hfL, fun σ τ => by rw [hf, tensor_ρ_apply]; rfl⟩

end Tensor

section Main

variable {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]

/-- The body of `NormalizerCocycleLiftStatement` for fixed data. -/
theorem exists_normalizerCocycle
    (H : GroupScheme (Spec (CommRingCat.of F))) (hH : IsConnectedReductive H)
    (U : CommGroupScheme (Spec (CommRingCat.of F))) (i : U.toGrp ⟶ H) (hi : IsMaximalTorus i)
    [IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj H).X.hom]
    {I : Type u}
    (P : RootDatum I
      (characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj U))
      (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj U)))
    (hP : IsRootDatumOf (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj U)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map i) P)
    (ρ : (K ≃ₐ[F] K) →* RootPairing.Aut P)
    (hρ : ∀ (σ : K ≃ₐ[F] K)
      (ν : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj U)),
      (ρ σ).coweightEquiv ν = torusAction F K U σ⁻¹ ν)
    (w : (K ≃ₐ[F] K) → P.weylGroup) (hwc : IsLocallyConstant w)
    (hwm : ∀ σ τ : K ≃ₐ[F] K, (w (σ * τ) : RootPairing.Aut P) * ρ (σ * τ) =
      ((w σ : RootPairing.Aut P) * ρ σ) * ((w τ : RootPairing.Aut P) * ρ τ))
    (hell : ∀ ν : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj U),
      (∀ σ : K ≃ₐ[F] K, ((w σ : RootPairing.Aut P) * ρ σ).coweightEquiv ν = ν) → ν = 0) :
    ∃ n : (K ≃ₐ[F] K) → rationalPoints (baseChanged F K H),
      IsLocallyConstant n ∧
      (∀ σ τ : K ≃ₐ[F] K, n (σ * τ) = n σ * rationalConjugate F K H σ (n τ)) ∧
      ∀ σ : K ≃ₐ[F] K,
        ∃ θ : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj U ≅
            (CommGroupScheme.baseChange (algebraBaseMap F K)).obj U,
          IsNormalizingPoint (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj U)
            ((GroupScheme.baseChange (algebraBaseMap F K)).map i) (n σ) θ ∧
          ∀ ν : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj U),
            torusAction F K U σ ν ≫ θ.hom =
              ((w σ⁻¹ : RootPairing.Aut P) * ρ σ⁻¹).coweightEquiv ν := by
  /- Structural input: the base change of `i` is a split maximal torus whose centralizer is
  the torus itself. -/
  have : Smooth H.X.hom := hH.smooth
  have : IsAffineHom H.X.hom := hH.isAffineHom
  have hHK : IsConnectedReductive ((GroupScheme.baseChange (algebraBaseMap F K)).obj H) :=
    hH.baseChange_of_algebraicExtension
  have hiK : IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj U)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map i) :=
    maximalTorusBaseChangeForward F K H U i hi
  have : IsClosedImmersion ((GroupScheme.baseChange (algebraBaseMap F K)).map i).hom.hom.left :=
    hiK.2.1
  have : Mono ((GroupScheme.baseChange (algebraBaseMap F K)).map i).hom.hom.left :=
    ((IsClosedImmersion.iff_isFinite_and_mono
      ((GroupScheme.baseChange (algebraBaseMap F K)).map i).hom.hom.left).1 hiK.2.1).2
  have hT := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := K) U hi.1
  have hcent := maximalTorusCentralizer K _ hHK _ _ hiK
  have : Module.Free (ULift.{u} ℤ)
      (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj U)) :=
    TorusPointsTensorGalois.latticeRepresentation_free F K U hT
  /- Weyl lifts and the twisted action on cocharacters. -/
  choose nL θL hnL hθL using fun u : P.weylGroup =>
    hP.exists_isNormalizingPoint_comp_eq_coweightEquiv u.2
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Representation (ULift.{u} ℤ) (K ≃ₐ[F] K)
      (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj U)),
      ∀ σ ν, ψ σ ν = ((w σ⁻¹ : RootPairing.Aut P) * ρ σ⁻¹).coweightEquiv ν :=
    ⟨twistRepresentation.{u} (fun σ => (w σ : RootPairing.Aut P) * ρ σ) hwm, fun _ _ => rfl⟩
  obtain ⟨n', hn'eq⟩ : ∃ n' : (K ≃ₐ[F] K) → rationalPoints (baseChanged F K H),
      ∀ σ, n' σ = rationalConjugate F K H σ (nL (w σ⁻¹)) := ⟨_, fun _ => rfl⟩
  obtain ⟨θ', hθ'eq⟩ : ∃ θ' : (K ≃ₐ[F] K) →
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj U ≅
        (CommGroupScheme.baseChange (algebraBaseMap F K)).obj U),
      ∀ σ, θ' σ = torusAutGaloisTransport F K σ (θL (w σ⁻¹)) := ⟨_, fun _ => rfl⟩
  have hn' : ∀ σ, IsNormalizingPoint (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj U)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map i) (n' σ) (θ' σ) := by
    intro σ
    rw [hn'eq, hθ'eq]
    exact (hnL (w σ⁻¹)).rationalConjugate F K i σ
  have hθ' : ∀ σ ν, torusAction F K U σ ν ≫ (θ' σ).hom = ψ σ ν := by
    intro σ ν
    rw [hθ'eq, torusAction_comp_torusAutGaloisTransport, hθL, hψ, coweightEquiv_mul_apply, hρ,
      inv_inv]
  /- Tensor points and the defect of `n'`. -/
  have hj : ∀ a b, torusPoint F K i (a + b) = torusPoint F K i a * torusPoint F K i b :=
    torusPoint_add i
  have hinj : Function.Injective (torusPoint F K i) := torusPoint_injective i hT
  have hr : ∀ σ τ x, rationalConjugate F K H (σ * τ) x =
      rationalConjugate F K H σ (rationalConjugate F K H τ x) :=
    fun σ τ x => rationalConjugate_mul F K H σ τ x
  have hact : ∀ σ a, n' σ * rationalConjugate F K H σ (torusPoint F K i a) * (n' σ)⁻¹ =
      torusPoint F K i (tensorAction ψ σ a) :=
    fun σ a => conj_rationalConjugate_torusPoint i (hn' σ) σ (ψ σ) (hθ' σ) a
  have hdef : ∀ σ τ, ∃ a, torusPoint F K i a =
      n' σ * rationalConjugate F K H σ (n' τ) * (n' (σ * τ))⁻¹ := by
    intro σ τ
    have hm := ((hn' σ).mul ((hn' τ).rationalConjugate F K i σ)).mul (hn' (σ * τ)).inv
    have hθd : (θ' (σ * τ)).symm ≪≫ (torusAutGaloisTransport F K σ (θ' τ) ≪≫ θ' σ) =
        Iso.refl _ := by
      apply eq_refl_of_comp_hom_eq hP.1 hT
      have key : ∀ l, torusAction F K U (σ * τ) l ≫
          (torusAutGaloisTransport F K σ (θ' τ)).hom ≫ (θ' σ).hom =
            torusAction F K U (σ * τ) l ≫ (θ' (σ * τ)).hom := by
        intro l
        have e2 : torusAction F K U (σ * τ) l = torusAction F K U σ (torusAction F K U τ l) :=
          LinearMap.congr_fun (map_mul (torusAction F K U) σ τ) l
        rw [hθ' (σ * τ), e2, ← Category.assoc, torusAction_comp_torusAutGaloisTransport, hθ',
          hθ']
        exact (LinearMap.congr_fun (map_mul ψ σ τ) l).symm
      intro ν
      have key' := key (torusAction F K U (σ * τ)⁻¹ (ν ≫ (θ' (σ * τ)).inv))
      rw [Representation.self_inv_apply] at key'
      rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, ← Category.assoc ν, key', Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    rw [hθd] at hm
    have hm' : n' σ * rationalConjugate F K H σ (n' τ) * (n' (σ * τ))⁻¹ ∈
        centralizerPoints (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj U)
          ((GroupScheme.baseChange (algebraBaseMap F K)).map i) := hm
    have hmem := centralizerPoints_le_torusCentralizer
      (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj U)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map i) hm'
    rw [hcent] at hmem
    exact exists_torusPoint_eq i hT hmem
  obtain ⟨c, hc⟩ : ∃ c : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) → _, ∀ σ τ,
      torusPoint F K i (c (σ, τ)) = n' σ * rationalConjugate F K H σ (n' τ) * (n' (σ * τ))⁻¹ := by
    choose c₀ hc₀ using hdef
    exact ⟨fun p => c₀ p.1 p.2, hc₀⟩
  /- A finite Galois level below which everything is invariant. -/
  obtain ⟨L₁, hL₁⟩ := GaloisCohomology.Local.exists_finiteGalois_rightInvariant F K hwc
  obtain ⟨L₂, hL₂⟩ := exists_finiteGalois_torusAction_eq F K U hi.1
  have : Finite (Set.range w) := hwc.range_finite.to_subtype
  obtain ⟨E, hEfin, hE⟩ :=
    Geometry.Building.TwistedGeneratorReduction.exists_finite_fixing_rationalPoints F K (G := H)
      (fun u : Set.range w => nL u.1)
  have : FiniteDimensional F E := hEfin
  obtain ⟨L₃, hL₃⟩ := exists_finiteGalois_le F K E
  let L₀ : FiniteGaloisIntermediateField F K := L₁ ⊔ L₂ ⊔ L₃
  have hle₁ : L₁.toIntermediateField ≤ L₀.toIntermediateField :=
    show L₁ ≤ L₀ from le_sup_left.trans le_sup_left
  have hle₂ : L₂.toIntermediateField ≤ L₀.toIntermediateField :=
    show L₂ ≤ L₀ from le_sup_right.trans le_sup_left
  have hle₃ : L₃.toIntermediateField ≤ L₀.toIntermediateField :=
    show L₃ ≤ L₀ from le_sup_right
  have hN : L₀.toIntermediateField.fixingSubgroup.Normal := inferInstance
  have hN₁ := IntermediateField.fixingSubgroup_le hle₁
  have hN₂ := IntermediateField.fixingSubgroup_le hle₂
  have hN₃ := IntermediateField.fixingSubgroup_le hle₃
  have hconj : ∀ τ, ∀ m ∈ L₀.toIntermediateField.fixingSubgroup,
      τ⁻¹ * m * τ ∈ L₀.toIntermediateField.fixingSubgroup := by
    intro τ m hm
    have h := hN.conj_mem m hm τ⁻¹
    rwa [inv_inv] at h
  have hw1 : (w 1 : RootPairing.Aut P) = 1 := by
    have h := hwm 1 1
    simp only [mul_one, map_one] at h
    exact mul_eq_left.1 h.symm
  have hwN' : ∀ σ, ∀ m ∈ L₀.toIntermediateField.fixingSubgroup, w (m * σ) = w σ := by
    intro σ m hm
    rw [show m * σ = σ * (σ⁻¹ * m * σ) by simp [mul_assoc]]
    exact hL₁ σ _ (hN₁ (hconj σ m hm))
  have hfix : ∀ m ∈ L₀.toIntermediateField.fixingSubgroup, ∀ σ,
      rationalConjugate F K H m (nL (w σ)) = nL (w σ) := fun m hm σ =>
    hE m (hL₃ (hN₃ hm)) ⟨w σ, σ, rfl⟩
  have hR : ∀ σ, ∀ m ∈ L₀.toIntermediateField.fixingSubgroup, n' (σ * m) = n' σ := by
    intro σ m hm
    rw [hn'eq, hn'eq, mul_inv_rev, hwN' σ⁻¹ m⁻¹ (inv_mem hm), rationalConjugate_mul,
      hfix m hm]
  have hC : ∀ τ, ∀ m ∈ L₀.toIntermediateField.fixingSubgroup,
      rationalConjugate F K H m (n' τ) = n' τ := by
    intro τ m hm
    rw [hn'eq, ← rationalConjugate_mul, show m * τ = τ * (τ⁻¹ * m * τ) by simp [mul_assoc],
      rationalConjugate_mul, hfix _ (hconj τ m hm)]
  have hcfin : ∀ σ τ, ∀ m ∈ L₀.toIntermediateField.fixingSubgroup,
      c (σ * m, τ) = c (σ, τ) ∧ c (σ, τ * m) = c (σ, τ) := by
    intro σ τ m hm
    constructor
    · apply hinj
      rw [hc, hc, hR σ m hm, rationalConjugate_mul, hC τ m hm,
        show σ * m * τ = σ * τ * (τ⁻¹ * m * τ) by simp [mul_assoc], hR _ _ (hconj τ m hm)]
    · apply hinj
      rw [hc, hc, hR τ m hm, ← mul_assoc σ τ m, hR _ m hm]
  have hψN : ∀ m ∈ L₀.toIntermediateField.fixingSubgroup, ψ m = 1 := by
    intro m hm
    have hwm' : (w m⁻¹ : RootPairing.Aut P) = 1 := by
      rw [← hw1, show m⁻¹ = m⁻¹ * 1 by rw [mul_one], hwN' 1 m⁻¹ (inv_mem hm)]
    apply LinearMap.ext
    intro ν
    rw [hψ, coweightEquiv_mul_apply, hwm', hρ, inv_inv, Module.End.one_apply]
    exact hL₂ m (hN₂ hm) ν
  have hell' : ∀ x, (∀ σ, ψ σ x = x) → x = 0 := by
    intro x hx
    refine hell x fun σ => ?_
    have h := hx σ⁻¹
    rwa [hψ, inv_inv] at h
  /- Split the defect and correct `n'`. -/
  have hcoc : ∀ σ τ υ, c (σ * τ, υ) + c (σ, τ) = tensorAction ψ σ (c (τ, υ)) + c (σ, τ * υ) :=
    fun σ τ υ => defect_cocycle hj hinj hr hact hc σ τ υ
  obtain ⟨L, f, hfL, hf⟩ := exists_coboundary_tensor ψ L₀ hψN hell' c hcoc hcfin
  refine ⟨fun σ => torusPoint F K i (-f σ) * n' σ, ?_, fun σ τ => ?_, fun σ => ?_⟩
  · apply GaloisCohomology.Local.isLocallyConstant_of_rightInvariant F K _
      (L ⊔ L₀).toIntermediateField
    intro σ m hm
    have hmL : m ∈ L.toIntermediateField.fixingSubgroup :=
      IntermediateField.fixingSubgroup_le
        (show L.toIntermediateField ≤ (L ⊔ L₀).toIntermediateField from
          le_sup_left (a := L) (b := L₀)) hm
    have hm₀ : m ∈ L₀.toIntermediateField.fixingSubgroup :=
      IntermediateField.fixingSubgroup_le
        (show L₀.toIntermediateField ≤ (L ⊔ L₀).toIntermediateField from
          le_sup_right (a := L) (b := L₀)) hm
    show torusPoint F K i (-f (σ * m)) * n' (σ * m) = torusPoint F K i (-f σ) * n' σ
    rw [hfL σ m hmL, hR σ m hm₀]
  · exact mul_defect_coboundary hj hact hc (fun σ a => map_neg (tensorAction ψ σ) a) hf σ τ
  · refine ⟨θ' σ ≪≫ Iso.refl _, ?_, fun ν => ?_⟩
    · have h0 : IsNormalizingPoint (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj U)
          ((GroupScheme.baseChange (algebraBaseMap F K)).map i) (torusPoint F K i (-f σ))
          (Iso.refl _) :=
        torusPoint_mem_centralizerPoints i (-f σ)
      exact h0.mul (hn' σ)
    · rw [Iso.trans_hom, Iso.refl_hom, Category.comp_id, hθ', hψ]


/-- Every elliptic Weyl cocycle twisted by a Galois action on a root datum of a maximal torus
lifts to a locally constant normalizer cocycle. -/
theorem normalizerCocycleLift : NormalizerCocycleLiftStatement.{u} := by
  intro F K _ _ _ _ _ _ _ H hH U i hi _ I P hP ρ hρ w hwc hwm hell
  exact exists_normalizerCocycle H hH U i hi P hP ρ hρ w hwc hwm hell

end Main

end Langlands.Endoscopy.LocalDuality.NormalizerCocycleLift
