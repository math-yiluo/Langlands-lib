import Langlands.Endoscopy.LieKernel.Comparison
import Langlands.Endoscopy.Weighted.DiagramLieCoverTorus
import Langlands.GroupScheme.Reductive.InvariantFormExtension
import Langlands.GroupScheme.Lie.GaloisFixedDescent
import Langlands.GroupScheme.Lie.KernelBaseChangeSpan
import Langlands.GroupScheme.Lie.TangentGaloisTransport
import Langlands.GroupScheme.Lie.BracketBaseChange
import Langlands.Algebra.WeightInvariantForm
import Langlands.Endoscopy.Nonstandard.IdentifiedCentralizersProof

/-! # Rational invariant pairings with prescribed toral values -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.PairingDescent

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Nonstandard StableToralClassProof LocalDuality
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie

set_option maxHeartbeats 1000000

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

local notation "G_K" => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G

local instance baseChangeAffine : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

section Galois

variable [LocallyOfFiniteType G.X.hom] (d : GaloisPinningData F K G)

local instance baseChangeFiniteType : LocallyOfFiniteType (G_K).X.hom := by
  change LocallyOfFiniteType (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

open IdentifiedCentralizersProof (galPoint exists_point)
omit [LocallyOfFiniteType G.X.hom] in
/-- The zero weight space consists of toral vectors. -/
theorem exists_toralVector {x : Additive (lieKernel G_K K)}
    (hx : x ∈ weightSpace d.toSplitPinning.inclusion 0) :
    ∃ t, x = Ngo.toralVector d.toSplitPinning t := by
  have : IsAffineHom d.toSplitPinning.torus.toGrp.X.hom := d.isSplitTorus.isAffineHom
  have : IsClosedImmersion d.toSplitPinning.inclusion.hom.hom.left := d.isMaximalTorus.2.1
  have : Mono d.toSplitPinning.inclusion.hom.hom := Over.mono_of_mono_left _
  have hx' := AbsoluteBorelOvergroup.weightSpace_zero_le_tangentSubmodule d.isConnectedReductive
    d.isSplitTorus d.toSplitPinning.inclusion d.isMaximalTorus le_rfl hx
  obtain ⟨ξ, rfl⟩ := (RelativeRoot.tangentSubmodule_range d.toSplitPinning.inclusion).le hx'
  exact ⟨ξ.toMul, rfl⟩

omit [LocallyOfFiniteType G.X.hom] in
/-- Toral vectors move under the Galois action on the base-changed Lie algebra. -/
theorem galoisEquiv_toralVector (σ : K ≃ₐ[F] K) (t : lieKernel d.toSplitPinning.torus.toGrp K) :
    Lie.baseChangeGaloisEquiv F K G σ (Ngo.toralVector d.toSplitPinning t) =
      Ngo.toralVector d.toSplitPinning (galoisTwist d σ t) := by
  rw [Lie.baseChangeGaloisEquiv_apply, galoisTwist_vector, LinearEquiv.symm_apply_apply]

variable [CharZero K]

set_option maxRecDepth 8192

/-- **Galois equivariance.** A symmetric bracket-invariant form on `Lie(G_K)(K)` whose toral
values are given by a Galois-equivariant form on toral points is Galois equivariant. -/
theorem form_galois (p : LinearMap.BilinForm K (ToralPoint (pinningDatum d) K))
    (hσp : ∀ (σ : K ≃ₐ[F] K) (U V : ToralPoint (pinningDatum d) K),
      p (galPoint d σ U) (galPoint d σ V) = σ (p U V))
    (B : LinearMap.BilinForm K (Additive (lieKernel G_K K))) (hBs : B.IsSymm)
    (hBl : ∀ z x y : Additive (lieKernel G_K K), B ⁅z, x⁆ y + B x ⁅z, y⁆ = 0)
    (htor : ∀ (ξ ζ : lieKernel d.toSplitPinning.torus.toGrp K)
      (U V : ToralPoint (pinningDatum d) K), (∀ χ, coord ξ χ = U χ) → (∀ χ, coord ζ χ = V χ) →
      B (Ngo.toralVector d.toSplitPinning ξ) (Ngo.toralVector d.toSplitPinning ζ) = p U V)
    (σ : K ≃ₐ[F] K) (x y : Additive (lieKernel G_K K)) :
    B (Lie.baseChangeGaloisEquiv F K G σ x) (Lie.baseChangeGaloisEquiv F K G σ y) =
      σ (B x y) := by
  classical
  let τ := Lie.baseChangeGaloisEquiv F K G σ
  have hτ (c : K) (z : Additive (lieKernel G_K K)) : τ (c • z) = σ c • τ z :=
    LinearEquiv.map_smulₛₗ τ c z
  let D : LinearMap.BilinForm K (Additive (lieKernel G_K K)) :=
    LinearMap.mk₂ K (fun x y => σ.symm (B (τ x) (τ y)) - B x y)
      (fun x x' y => by simp only [map_add, LinearMap.add_apply]; ring)
      (fun c x y => by
        simp only [hτ, map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul,
          AlgEquiv.symm_apply_apply]
        ring)
      (fun x y y' => by simp only [map_add]; ring)
      (fun c x y => by
        simp only [hτ, map_smul, smul_eq_mul, map_mul, AlgEquiv.symm_apply_apply]
        ring)
  have hDapp (x y) : D x y = σ.symm (B (τ x) (τ y)) - B x y := rfl
  have hD : D = 0 := by
    refine InvariantFormRoots.eq_zero_of_toral d.isConnectedReductive d.isSplitTorus
      d.toSplitPinning.inclusion d.isMaximalTorus d.rootDatum d.isRootDatum D ?_ ?_ ?_
    · refine LinearMap.BilinForm.isSymm_def.2 fun x y => ?_
      rw [hDapp, hDapp, hBs.eq (τ x) (τ y), hBs.eq x y]
    · intro z x y
      rw [hDapp, hDapp]
      have h1 : τ ⁅z, x⁆ = ⁅τ z, τ x⁆ := by
        set_option backward.isDefEq.respectTransparency false in
        exact Lie.baseChangeGaloisEquiv_lie F K σ G z x
      have h2 : τ ⁅z, y⁆ = ⁅τ z, τ y⁆ := by
        set_option backward.isDefEq.respectTransparency false in
        exact Lie.baseChangeGaloisEquiv_lie F K σ G z y
      rw [h1, h2]
      have h3 := hBl (τ z) (τ x) (τ y)
      have h4 := hBl z x y
      have h5 : σ.symm (B ⁅τ z, τ x⁆ (τ y)) + σ.symm (B (τ x) ⁅τ z, τ y⁆) = 0 := by
        rw [← map_add, h3, map_zero]
      linear_combination h5 - h4
    · intro x hx y hy
      obtain ⟨ξ, rfl⟩ := exists_toralVector d hx
      obtain ⟨ζ, rfl⟩ := exists_toralVector d hy
      obtain ⟨U, hU⟩ := exists_point d ξ
      obtain ⟨V, hV⟩ := exists_point d ζ
      rw [hDapp]
      change σ.symm (B (Lie.baseChangeGaloisEquiv F K G σ (Ngo.toralVector d.toSplitPinning ξ))
        (Lie.baseChangeGaloisEquiv F K G σ (Ngo.toralVector d.toSplitPinning ζ))) - _ = 0
      rw [galoisEquiv_toralVector, galoisEquiv_toralVector,
        htor _ _ (galPoint d σ U) (galPoint d σ V)
          (fun χ => coord_galoisTwist_point d σ hU χ) (fun χ => coord_galoisTwist_point d σ hV χ),
        hσp, AlgEquiv.symm_apply_apply, htor ξ ζ U V hU hV, sub_self]
  have h := congrArg (fun D : LinearMap.BilinForm K (Additive (lieKernel G_K K)) => D x y) hD
  simp only [hDapp, LinearMap.zero_apply, sub_eq_zero] at h
  exact (AlgEquiv.symm_apply_eq σ).mp h

/-- The base change of a rational Lie vector, as a vector of `Lie(G_K)(K)`. -/
abbrev extend (v : Space G) : Additive (lieKernel G_K K) :=
  (Lie.kernelBaseChangeLinearEquiv F K G K).symm (lieKernelMapLinear G (Algebra.ofId F K) v)

omit [LocallyOfFiniteType G.X.hom] [CharZero K] in
theorem extend_add (v w : Space G) : extend (K := K) (v + w) = extend v + extend w := by
  simp only [extend, map_add]

omit [LocallyOfFiniteType G.X.hom] [CharZero K] in
theorem extend_smul (c : F) (v : Space G) :
    extend (K := K) (c • v) = algebraMap F K c • extend v := by
  simp only [extend]
  rw [LinearMap.map_smulₛₗ, LinearEquiv.map_smul]
  rfl

omit [LocallyOfFiniteType G.X.hom] [CharZero K] in
theorem symm_adjoint (g : Lie.AffinePoints G K) (y : Additive (lieKernel G K)) :
    (Lie.kernelBaseChangeLinearEquiv F K G K).symm (adjoint G K g y) =
      adjoint G_K K ((Lie.affineBaseChangeEquiv F K G K).symm g)
        ((Lie.kernelBaseChangeLinearEquiv F K G K).symm y) := by
  apply (Lie.kernelBaseChangeLinearEquiv F K G K).injective
  rw [LinearEquiv.apply_symm_apply, Lie.kernelBaseChangeLinearEquiv_adjoint,
    LinearEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

omit [LocallyOfFiniteType G.X.hom] [CharZero K] in
theorem extend_smul_point (g : rationalPoints G) (v : Space G) :
    extend (K := K) (g • v) =
      adjoint G_K K ((Lie.affineBaseChangeEquiv F K G K).symm
        (Lie.affineMap G (Algebra.ofId F K) (AffineWeil.sectionsCoeffEquiv F G g))) (extend v) := by
  rw [extend, ← symm_adjoint]
  congr 1
  exact adjoint_naturality G (Algebra.ofId F K) _ v

omit [CharZero K] in
theorem extend_injective : Function.Injective (extend (K := K) (G := G)) := fun _ _ h =>
  Lie.lieKernelMapLinear_base_injective F K G ((Lie.kernelBaseChangeLinearEquiv F K G K).symm.injective h)

/-- **Descent.** A symmetric nondegenerate form on geometric toral points that is invariant
under the Weyl group and equivariant for the Galois action yields an invariant nonsingular
symmetric form on the rational Lie algebra whose values at conjugates of toral vectors are those
of the given form. -/
theorem exists_pairing [CharZero F] [IsAlgClosure F K]
    (p : LinearMap.BilinForm K (ToralPoint (pinningDatum d) K)) (hs : p.IsSymm)
    (hnd : p.Nondegenerate)
    (hW : ∀ w : d.toSplitPinning.rootDatum.weylGroup, ∀ U V : ToralPoint (pinningDatum d) K,
      p (U.comp w.val.weightEquiv.toLinearMap) (V.comp w.val.weightEquiv.toLinearMap) = p U V)
    (hσp : ∀ (σ : K ≃ₐ[F] K) (U V : ToralPoint (pinningDatum d) K),
      p (galPoint d σ U) (galPoint d σ V) = σ (p U V)) :
    ∃ P : Pairing G, ∀ (g : Lie.AffinePoints G K) (v w : Space G)
      (U V : ToralPoint (pinningDatum d) K),
      adjoint G K g (lieKernelMapLinear G (Algebra.ofId F K) v) = DiagramLieCoverTorus.vec d U →
      adjoint G K g (lieKernelMapLinear G (Algebra.ofId F K) w) = DiagramLieCoverTorus.vec d V →
      algebraMap F K (P.form v w) = p U V := by
  classical
  have : IsGalois F K := IsAlgClosure.isGalois F K
  let e : (characterLattice d.toSplitPinning.torus →+ K) ≃ₗ[K] ToralPoint (pinningDatum d) K :=
    addMonoidHomLequivInt K
  let q := LinearMap.BilinForm.congr e.symm p
  have hq (U V) : q U V = p (e U) (e V) := by
    simp only [q, LinearMap.BilinForm.congr_apply, LinearEquiv.symm_symm]
  have hqs : q.IsSymm := LinearMap.BilinForm.isSymm_def.2 fun U V => by rw [hq, hq, hs.eq]
  have hqnd : q.Nondegenerate := hnd.congr e.symm
  have hqW : ∀ w : d.toSplitPinning.rootDatum.weylGroup, ∀ U V,
      q (U.comp w.val.weightEquiv.toLinearMap.toAddMonoidHom)
        (V.comp w.val.weightEquiv.toLinearMap.toAddMonoidHom) = q U V := by
    intro w U V
    rw [hq, hq]
    exact hW w (e U) (e V)
  obtain ⟨B, hBs, hBnd, hBg, hBl, htor⟩ :=
    InvariantFormExtension.exists_invariantForm (k := K) (G := G_K) d.toSplitPinning q hqs hqnd hqW
  have htor' : ∀ (ξ ζ : lieKernel d.toSplitPinning.torus.toGrp K)
      (U V : ToralPoint (pinningDatum d) K), (∀ χ, coord ξ χ = U χ) → (∀ χ, coord ζ χ = V χ) →
      B (Ngo.toralVector d.toSplitPinning ξ) (Ngo.toralVector d.toSplitPinning ζ) = p U V := by
    intro ξ ζ U V hU hV
    rw [htor ξ ζ (e.symm U) (e.symm V) hU hV, hq, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  have hBσ := form_galois d p hσp B hBs hBl htor'
  have hfix (v w : Space G) : B (extend v) (extend w) ∈ Set.range (algebraMap F K) := by
    rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
    intro σ
    have hj (v : Space G) : Lie.baseChangeGaloisEquiv F K G σ (extend v) = extend v := by
      rw [Lie.baseChangeGaloisEquiv_apply, extend, LinearEquiv.apply_symm_apply,
        Lie.lieKernelMapLinear_base_fixed]
    rw [← hBσ σ, hj, hj]
  let f : Space G → Space G → F := fun v w => (hfix v w).choose
  have hf (v w) : algebraMap F K (f v w) = B (extend v) (extend w) := (hfix v w).choose_spec
  have inj := (algebraMap F K).injective
  let Pf : LinearMap.BilinForm F (Space G) := LinearMap.mk₂ F f
    (fun v v' w => inj (by rw [map_add, hf, hf, hf, extend_add, map_add, LinearMap.add_apply]))
    (fun c v w => inj (by
      rw [smul_eq_mul, map_mul, hf, hf, extend_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]))
    (fun v w w' => inj (by rw [map_add, hf, hf, hf, extend_add, map_add]))
    (fun c v w => inj (by rw [smul_eq_mul, map_mul, hf, hf, extend_smul, map_smul, smul_eq_mul]))
  have hPf (v w) : algebraMap F K (Pf v w) = B (extend v) (extend w) := hf v w
  have hPs : Pf.IsSymm := LinearMap.BilinForm.isSymm_def.2 fun v w =>
    inj (by rw [hPf, hPf, hBs.eq])
  have hPnd : Pf.Nondegenerate := by
    refine Algebra.WeightInvariantForm.nondegenerate_of_separatingLeft hPs fun v hv => ?_
    have h0 : ∀ y, B (extend v) y = 0 := by
      intro y
      let φ : Additive (lieKernel G K) →ₗ[K] K :=
        (B (extend v)).comp (Lie.kernelBaseChangeLinearEquiv F K G K).symm.toLinearMap
      have hle : Submodule.span K (Set.range (lieKernelMapLinear G (Algebra.ofId F K))) ≤
          LinearMap.ker φ := by
        rw [Submodule.span_le]
        rintro _ ⟨w, rfl⟩
        change B (extend v) (extend w) = 0
        rw [← hPf, hv w, map_zero]
      have hy := hle (Lie.mem_span_range_lieKernelMapLinear G K
        (Lie.kernelBaseChangeLinearEquiv F K G K y))
      simpa [φ] using hy
    apply extend_injective (K := K)
    rw [hBnd.1 _ h0]
    simp only [extend, map_zero]
  refine ⟨⟨Pf, hPs, hPnd, fun g x y => inj ?_⟩, ?_⟩
  · rw [hPf, hPf, extend_smul_point, extend_smul_point, hBg]
  · intro g v w U V hv hw
    rw [hPf]
    have hvU : adjoint G_K K ((Lie.affineBaseChangeEquiv F K G K).symm g) (extend v) =
        Ngo.toralVector d.toSplitPinning (DiagramLieCoverTorus.tangent d U) := by
      rw [extend, ← symm_adjoint, hv]
      exact LinearEquiv.symm_apply_apply _ _
    have hwV : adjoint G_K K ((Lie.affineBaseChangeEquiv F K G K).symm g) (extend w) =
        Ngo.toralVector d.toSplitPinning (DiagramLieCoverTorus.tangent d V) := by
      rw [extend, ← symm_adjoint, hw]
      exact LinearEquiv.symm_apply_apply _ _
    rw [← hBg ((Lie.affineBaseChangeEquiv F K G K).symm g), hvU, hwV]
    exact htor' _ _ U V (DiagramLieCoverTorus.coord_tangent d U)
      (DiagramLieCoverTorus.coord_tangent d V)

end Galois

end Langlands.Endoscopy.LieKernel.PairingDescent
