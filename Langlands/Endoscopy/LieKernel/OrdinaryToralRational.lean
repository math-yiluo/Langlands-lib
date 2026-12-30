import Langlands.Endoscopy.LieKernel.OrdinaryRoots
import Langlands.Endoscopy.Weighted.StableToralClassProof
import Langlands.GroupScheme.Reductive.GaloisPinningMaximalSplit
import Langlands.GroupScheme.Rational.TorusCentralizerQuasiSplit
import Langlands.GroupScheme.Lie.GaloisTowerCharacterValue

/-! # Rational representatives from Galois action on regular toral coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieKernel.OrdinaryToralRational

open GroupScheme Weighted LieTrace LocalDuality TransferFactor Langlands.Ngo
  StableToralClassProof QuasiSplitRegularLieOrbitProof

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]

local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "CBC" => CommGroupScheme.baseChange (algebraBaseMap F K)
local notation "G_K" => CategoryTheory.Functor.obj BC G

private local instance : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

/-- The Galois-stable base gives a rational regular cocharacter. Its centralizer
is a torus, giving quasi-splitness over the original field. -/
theorem quasiSplit [IsGalois F K] (hG : IsConnectedReductive G)
    (d : GaloisPinningData F K G) (hs : IsRationalSplitting d) : IsQuasiSplit G := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨ν, hν⟩ := d.exists_regularCocharacter hs.1
  have : IsClosedImmersion d.inclusion.hom.hom.left := d.isClosedSubgroup_inclusion
  refine IsSplitTorus.isQuasiSplit_of_torusCentralizer (A := Gm (Spec (CommRingCat.of F)))
    isSplitTorus_gm hG (CommGroupScheme.groupHom ν ≫ d.inclusion) d.inclusion
    ⟨Over.mono_of_mono_left _, ?_⟩ d.isTorus_torus
  rw [torusCentralizer_gm_eq_dynamicCentralizer]
  exact le_antisymm (range_le_centralizer_groupHom_comp d.inclusion ν) (d.centralizer_le_range ν hν)

/-- Equivariance of character differentials in base change coordinates. -/
theorem eval_galois (T : CommGroupScheme (Spec (CommRingCat.of F))) (σ : K ≃ₐ[F] K)
    (t u : lieKernel ((CBC).obj T).toGrp K)
    (hu : Lie.kernelBaseChangeEquiv F K T.toGrp K u =
      lieKernelMap T.toGrp σ.toAlgHom (Lie.kernelBaseChangeEquiv F K T.toGrp K t))
    (χ : characterLattice ((CBC).obj T)) :
    coord u (characterLattice.galoisRepresentation F K T σ χ) = σ (coord t χ) := by
  have hz : lieKernelMap T.toGrp σ.symm.toAlgHom (Lie.kernelBaseChangeEquiv F K T.toGrp K u) =
      Lie.kernelBaseChangeEquiv F K T.toGrp K t := by
    have hs : σ.symm.toAlgHom.comp σ.toAlgHom = AlgHom.id F K := by ext; simp
    rw [hu, ← lieKernelMap_comp, hs, lieKernelMap_id]
  have h := GaloisPointComparison.characterValue_galoisRepresentation_untwist F K σ T χ
    (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of F) σ.symm.toAlgHom)
    (fun m => TrivSqZeroExt.ext (σ.symm_apply_apply m) (map_zero σ.symm))
    u.val t.val (congrArg Subtype.val hz)
  apply σ.symm.injective
  rw [AlgEquiv.symm_apply_apply]
  exact congrArg (fun z : (DualNumber K)ˣ => z.val.snd) h

/-- A Weyl correction on the Galois action makes the geometric orbit stable. -/
theorem stable_of_weyl (d : GaloisPinningData F K G)
    (t : lieKernel d.toSplitPinning.torus.toGrp K) (σ : K ≃ₐ[F] K)
    (w : d.toSplitPinning.rootDatum.weylGroup)
    (hw : ∀ χ, coord t (w.val.weightEquiv ((d.galoisAction σ).weightEquiv χ)) = σ (coord t χ)) :
    ∃ g : Lie.AffinePoints G K, adjoint G K g (lieKernelMapLinear G σ.toAlgHom
      (Lie.kernelBaseChangeLinearEquiv F K G K (toralVector d.toSplitPinning t))) =
        Lie.kernelBaseChangeLinearEquiv F K G K (toralVector d.toSplitPinning t) := by
  obtain ⟨g, u, hu, hg⟩ := weyl_coord d.toSplitPinning w t
  let κ := Lie.kernelBaseChangeEquiv F K d.torus.toGrp K
  let t' := κ.symm (lieKernelMap d.torus.toGrp σ.toAlgHom (κ t))
  have he : u = t' := by
    apply coord_injective d.toSplitPinning.isSplitTorus
    intro χ
    obtain ⟨ψ, rfl⟩ := (d.galoisAction σ).weightEquiv.surjective χ
    exact (hu _).trans ((hw ψ).trans
      (eval_galois d.torus σ t t' (κ.apply_symm_apply _) ψ).symm)
  have hext : lieKernelMapLinear G σ.toAlgHom
        (Lie.kernelBaseChangeLinearEquiv F K G K (toralVector d.toSplitPinning t)) =
      Lie.kernelBaseChangeLinearEquiv F K G K (toralVector d.toSplitPinning t') := by
    apply Additive.toMul.injective
    change lieKernelMap G σ.toAlgHom (Lie.kernelBaseChangeEquiv F K G K
        (Lie.targetMap ((BC).map d.inclusion) K t)) =
      Lie.kernelBaseChangeEquiv F K G K (Lie.targetMap ((BC).map d.inclusion) K t')
    rw [Lie.kernelBaseChangeEquiv_target, Lie.kernelBaseChangeEquiv_target]
    dsimp only [t', κ]
    rw [MulEquiv.apply_symm_apply, lieKernelMap_target]
  refine ⟨(Lie.affineBaseChangeEquiv F K G K g)⁻¹, ?_⟩
  rw [hext, ← he, ← hg, Lie.kernelBaseChangeLinearEquiv_adjoint, StableToralClassProof.adjoint_inv_apply]

omit [LocallyOfFiniteType G.X.hom] in
/-- A point of the Kostant slice of a Galois-compatible pinning whose adjoint orbit in
`Lie(G)(K)` is stable under `σ` is fixed by `σ`. -/
theorem slice_fixed_of_stable (D : GaloisCompatiblePinningData F K G)
    (hc : GoodCharacteristic K D.pinning.base)
    {χ : Lie.vectorScheme G_K ⟶ toralBase K D.pinning.rootDatum}
    (hχ : IsCharacteristicMap D.pinning χ)
    {ε : toralBase K D.pinning.rootDatum ⟶ Lie.vectorScheme G_K}
    (hε : IsKostantSection D.pinning χ ε)
    {Y : Additive (lieKernel G_K K)} (hY : InKostantSlice D.pinning Y)
    {g : Lie.AffinePoints G K} {Z : Additive (lieKernel G K)}
    (hg : adjoint G K g (Lie.kernelBaseChangeLinearEquiv F K G K Y) = Z)
    (σ : K ≃ₐ[F] K)
    (hσ : ∃ g₁ : Lie.AffinePoints G K, adjoint G K g₁ (lieKernelMapLinear G σ.toAlgHom Z) = Z) :
    lieKernelMapLinear G σ.toAlgHom (Lie.kernelBaseChangeLinearEquiv F K G K Y) =
      Lie.kernelBaseChangeLinearEquiv F K G K Y := by
  obtain ⟨g₁, hg₁⟩ := hσ
  set W := Lie.kernelBaseChangeLinearEquiv F K G K Y
  have hn : adjoint G K (Lie.affineMap G σ.toAlgHom g) (lieKernelMapLinear G σ.toAlgHom W) =
      lieKernelMapLinear G σ.toAlgHom Z := by
    rw [← adjoint_naturality, hg]
  have hconj : adjoint G K (g⁻¹ * (g₁ * Lie.affineMap G σ.toAlgHom g))
      (lieKernelMapLinear G σ.toAlgHom W) = W := by
    rw [StableToralClassProof.adjoint_mul_apply, StableToralClassProof.adjoint_mul_apply, hn, hg₁, ← hg, StableToralClassProof.adjoint_inv_apply]
  have hσY : Lie.baseChangeGaloisEquiv F K G σ Y =
      (Lie.kernelBaseChangeLinearEquiv F K G K).symm (lieKernelMapLinear G σ.toAlgHom W) :=
    Lie.baseChangeGaloisEquiv_apply F K G σ Y
  have hconj' : adjoint G K (g⁻¹ * (g₁ * Lie.affineMap G σ.toAlgHom g))
      (Lie.kernelBaseChangeLinearEquiv F K G K (Lie.baseChangeGaloisEquiv F K G σ Y)) =
      Lie.kernelBaseChangeLinearEquiv F K G K Y := by
    rw [hσY, LinearEquiv.apply_symm_apply]
    exact hconj
  have hχeq := hχ.adjoint_eq
    ((Lie.affineBaseChangeEquiv F K G K).symm (g⁻¹ * (g₁ * Lie.affineMap G σ.toAlgHom g)))
    (Lie.baseChangeGaloisEquiv F K G σ Y)
  have hbc : adjoint G_K K ((Lie.affineBaseChangeEquiv F K G K).symm
      (g⁻¹ * (g₁ * Lie.affineMap G σ.toAlgHom g))) (Lie.baseChangeGaloisEquiv F K G σ Y) = Y := by
    apply (Lie.kernelBaseChangeLinearEquiv F K G K).injective
    rw [Lie.kernelBaseChangeLinearEquiv_adjoint, MulEquiv.apply_symm_apply, hconj']
  rw [hbc] at hχeq
  have heq : Lie.baseChangeGaloisEquiv F K G σ Y = Y :=
    slice_eq hε (galoisKostantSlice F K G D hc σ Y hY) hY hχeq.symm
  rw [hσY, LinearEquiv.symm_apply_eq] at heq
  exact heq

/-- A regular toral tangent with Galois-stable Weyl orbit admits a rational
representative for a rational splitting. -/
theorem rational [CharZero F] [IsAlgClosure F K] (hG : IsConnectedReductive G)
    (d : GaloisPinningData F K G) (hs : IsRationalSplitting d)
    (t : lieKernel d.toSplitPinning.torus.toGrp K)
    (ht : ∀ i, coord t (d.toSplitPinning.rootDatum.root i) ≠ 0)
    (hstable : ∀ σ : K ≃ₐ[F] K, ∃ w : d.toSplitPinning.rootDatum.weylGroup,
      ∀ χ, coord t (w.val.weightEquiv ((d.galoisAction σ).weightEquiv χ)) = σ (coord t χ)) :
    ∃ (Y : Additive (lieKernel G F)) (g : Lie.AffinePoints G K),
      adjoint G K g (lieKernelMapLinear G (Algebra.ofId F K) Y) =
        Additive.ofMul (Lie.kernelBaseChangeEquiv F K G K
          (Lie.targetMap d.toSplitPinning.inclusion K t)) := by
  have : IsGalois F K := IsAlgClosure.isGalois F K
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hK : ringChar K = 0 := ringChar.eq_zero
  obtain ⟨D⟩ := quasiSplitClosurePinning F K G (quasiSplit hG d hs)
  have hcp : GoodCharacteristic K D.pinning.base := Or.inl hK
  have hcq : GoodCharacteristic K d.toSplitPinning.base := Or.inl hK
  obtain ⟨e, he, -⟩ := Ngo.chevalleyRestriction K _ D.pinning hcp
  have hχ : IsCharacteristicMap D.pinning (characteristicMapOf D.pinning e) := ⟨e, he, rfl⟩
  obtain ⟨ε, hε, -⟩ := Ngo.kostantSection K _ D.pinning hcp _ hχ
  have hb := (Lie.vectorActions ((GroupScheme.baseChange (algebraBaseMap F K)).obj G)).adjoint_spec
  have hZ := toral_mem_lieRegular d.toSplitPinning hcq _ hb t ht
  rw [← lieRegular_eq D.pinning d.toSplitPinning] at hZ
  obtain ⟨Y, hY, g, hg⟩ := slice_conjugate D.pinning hcp hb hχ hε _ hZ
  have hgG : adjoint G K (Lie.affineBaseChangeEquiv F K G K g)
      (Lie.kernelBaseChangeLinearEquiv F K G K Y) =
      Additive.ofMul (Lie.kernelBaseChangeEquiv F K G K
        (Lie.targetMap d.toSplitPinning.inclusion K t)) := by
    have h := congrArg (Lie.kernelBaseChangeLinearEquiv F K G K) hg
    rw [Lie.kernelBaseChangeLinearEquiv_adjoint] at h
    exact h
  obtain ⟨Y₀, hY₀⟩ := Lie.exists_lieKernelMapLinear_eq_of_fixed F K G
    ⟨Lie.kernelBaseChangeLinearEquiv F K G K Y, fun σ =>
      slice_fixed_of_stable D hcp hχ hε hY hgG σ (by
        obtain ⟨w, hw⟩ := hstable σ
        exact stable_of_weyl d t σ w hw)⟩
  exact ⟨Y₀, Lie.affineBaseChangeEquiv F K G K g, by rw [hY₀]; exact hgG⟩

end Langlands.Endoscopy.LieKernel.OrdinaryToralRational
