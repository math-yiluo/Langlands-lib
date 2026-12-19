import Langlands.Endoscopy.Weighted.QuasiSplitRegularLieOrbit
import Langlands.GroupScheme.Rational.QuasiSplitClosurePinningProof
import Langlands.GroupScheme.Rational.GaloisKostantSliceProof
import Langlands.GroupScheme.Absolute.MaximalTorusConjugacyProof
import Langlands.GroupScheme.Lie.VectorActionProof
import Langlands.GroupScheme.Lie.WeightSupportGalois
import Langlands.GroupScheme.Lie.GaloisFixedDescent
import Langlands.Ngo.ChevalleyRestrictionProof
import Langlands.Ngo.KostantSectionProof
import Langlands.Ngo.RegularOrbitProof
import Langlands.Ngo.LieRegularSemisimpleProof
import Langlands.Ngo.ToralTangentProof

/-! # Rational points of Galois-stable regular toral Lie orbits: proof -/

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry
open Langlands.GroupScheme Langlands.Ngo
open scoped _root_.CategoryTheory.MonObj

universe u

namespace Langlands.Endoscopy.Weighted.QuasiSplitRegularLieOrbitProof

set_option backward.isDefEq.respectTransparency false

section Split

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom]

/-- Two split pinnings over an algebraically closed field have character lattices of the same
rank, by conjugacy of maximal tori. -/
theorem finrank_characterLattice_eq [IsAlgClosed k] (p q : SplitPinning G) :
    Module.finrank ℤ (characterLattice p.torus) =
      Module.finrank ℤ (characterLattice q.torus) := by
  have := p.isConnectedReductive.smooth
  have := p.isConnectedReductive.connectedSpace
  obtain ⟨_, φ, -⟩ := maximalTorusConjugacy k G p.torus q.torus p.inclusion q.inclusion
    p.isMaximalTorus q.isMaximalTorus
  exact (characterLattice.congr φ).toIntLinearEquiv.finrank_eq

/-- The regular open depends on the pinning only through the rank of its torus. -/
theorem lieRegular_eq [IsAlgClosed k] (p q : SplitPinning G)
    (b : SchemeAction G (Lie.vectorScheme G)) : lieRegular p b = lieRegular q b := by
  have h : lieRegularSet p b = lieRegularSet q b := by
    ext x
    simp only [lieRegularSet, finrank_characterLattice_eq p q]
  apply TopologicalSpace.Opens.ext
  change interior (lieRegularSet p b) = interior (lieRegularSet q b)
  rw [h]

/-- A toral vector on which every root differential is nonzero lies in the regular open. -/
theorem toral_mem_lieRegular (q : SplitPinning G) (hc : GoodCharacteristic k q.base)
    (b : SchemeAction G (Lie.vectorScheme G)) (hb : Lie.RepresentsAdjoint G b)
    (t : lieKernel q.torus.toGrp k)
    (ht : ∀ i, (Lie.characterValue (q.rootDatum.root i) t.val : DualNumber k).snd ≠ 0) :
    Set.range (Lie.vectorPoints G k (toralVector q t)).left ⊆ lieRegular q b := by
  obtain ⟨e, he, -⟩ := Ngo.chevalleyRestriction k G q hc
  have hχ : IsCharacteristicMap q (characteristicMapOf q e) := ⟨e, he, rfl⟩
  obtain ⟨E, hE, -⟩ := toralTangent k q.torus q.isSplitTorus
  have hx := hE k t
  have hu : IsUnit ((E k t) (rootDiscriminant k q.rootDatum).val) := by
    let := Fintype.ofFinite q.rootIndex
    rw [rootDiscriminant_val, map_prod, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _
    rw [hx]
    exact ht i
  have hrs := (hχ.regularSemisimple_toral_iff hx 1).mpr hu
  rw [map_one, Module.End.one_apply] at hrs
  have hle := (lieRegularSemisimpleProof k G q hc _ hχ).1 b hb
  rintro _ ⟨w, rfl⟩
  have hw : w ∈ (Lie.vectorPoints G k (toralVector q t)).left ⁻¹ᵁ
      lieRegularSemisimple q (characteristicMapOf q e) := by
    rw [hrs]; trivial
  exact hle hw

/-- A tangent vector of the torus of a pinning on which every root differential is nonzero
lies in the regular open. -/
theorem toralVector_range_subset (p : SplitPinning G) (hc : GoodCharacteristic k p.base)
    (b : SchemeAction G (Lie.vectorScheme G)) (hb : Lie.RepresentsAdjoint G b)
    (t : lieKernel p.torus.toGrp k)
    (ht : ∀ i, (Lie.characterValue (p.rootDatum.root i) t.val : DualNumber k).snd ≠ 0) :
    Set.range (Lie.vectorPoints G k (toralVector p t)).left ⊆ lieRegular p b := by
  obtain ⟨e, he, _⟩ := chevalleyRestriction k G p hc
  let χ := characteristicMapOf p e
  have hχ : IsCharacteristicMap p χ := ⟨e, he, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, IsToralTangent t x := by
    obtain ⟨E, hE, _⟩ := toralTangent k p.torus p.isSplitTorus
    exact ⟨E k t, hE k t⟩
  have hu : IsUnit (x (rootDiscriminant k p.rootDatum).val) := by
    classical
    let := Fintype.ofFinite p.rootIndex
    rw [rootDiscriminant_val, map_prod]
    refine IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
    rw [hx]
    exact ht i
  have hrs := (hχ.regularSemisimple_toral_iff hx 1).mpr hu
  rw [map_one, Module.End.one_apply] at hrs
  have hle := (lieRegularSemisimpleProof k G p hc χ hχ).1 b hb
  rintro _ ⟨s, rfl⟩
  apply hle
  have hs : s ∈ (Lie.vectorPoints G k (toralVector p t)).left ⁻¹ᵁ lieRegularSemisimple p χ := by
    rw [hrs]
    trivial
  exact hs

/-- Over an algebraically closed field, a point of the regular open is conjugate to the point
of the Kostant slice with the same characteristic value. -/
theorem slice_conjugate [IsAlgClosed k] (p : SplitPinning G) (hc : GoodCharacteristic k p.base)
    {b : SchemeAction G (Lie.vectorScheme G)} (hb : Lie.RepresentsAdjoint G b)
    {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum} (hχ : IsCharacteristicMap p χ)
    {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G} (hε : IsKostantSection p χ ε)
    (x : Additive (lieKernel G k))
    (hx : Set.range (Lie.vectorPoints G k x).left ⊆ lieRegular p b) :
    ∃ y : Additive (lieKernel G k), InKostantSlice p y ∧
      ∃ g : Lie.AffinePoints G k, adjoint G k g y = x := by
  have horb := (Ngo.regularOrbit k G p hc b hb χ hχ ε hε).2
  refine ⟨(Lie.vectorPoints G k).symm ((Lie.vectorPoints G k x ≫ χ) ≫ ε), hε.mem _, ?_⟩
  apply horb.adjoint_conjugate hb hχ hε _ x _ hx
  · rw [Equiv.apply_symm_apply, Category.assoc, hε.1, Category.comp_id]
  · rw [Equiv.apply_symm_apply]
    rintro _ ⟨w, rfl⟩
    exact horb.range_section ⟨_, rfl⟩

/-- Two points of the Kostant slice with the same characteristic value are equal. -/
theorem slice_eq {p : SplitPinning G} {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G} (hε : IsKostantSection p χ ε)
    {A : Type u} [CommRing A] [Algebra k A] {x y : Additive (lieKernel G A)}
    (hx : InKostantSlice p x) (hy : InKostantSlice p y)
    (hxy : Lie.vectorPoints G A x ≫ χ = Lie.vectorPoints G A y ≫ χ) : x = y := by
  apply (Lie.vectorPoints G A).injective
  rw [← (hε.2 A x).mp hx, ← (hε.2 A y).mp hy, hxy]

end Split

section Galois

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

local notation "G_K" => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G

/-- The base change of an affine group scheme along a field extension is affine. -/
local instance baseChangeAffine : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

/-- An adjoint relation in `Lie(G)(K)` between images of `Lie(G_K)(K)` comes from the adjoint
relation in `Lie(G_K)(K)` for the corresponding point of `G_K`. -/
theorem adjoint_transfer {g : Lie.AffinePoints G K} {u v : Additive (lieKernel G_K K)}
    (h : adjoint G K g (Lie.kernelBaseChangeLinearEquiv F K G K u) =
      Lie.kernelBaseChangeLinearEquiv F K G K v) :
    adjoint G_K K ((Lie.affineBaseChangeEquiv F K G K).symm g) u = v := by
  apply (Lie.kernelBaseChangeLinearEquiv F K G K).injective
  rw [Lie.kernelBaseChangeLinearEquiv_adjoint, MulEquiv.apply_symm_apply, h]

/-- The adjoint representation is multiplicative. -/
theorem adjoint_mul_apply {A : Type} [CommRing A] [Algebra F A] (g h : Lie.AffinePoints G A)
    (x : Additive (lieKernel G A)) : adjoint G A (g * h) x = adjoint G A g (adjoint G A h x) := by
  rw [map_mul, Module.End.mul_apply]

/-- `Ad(g⁻¹)` undoes `Ad(g)`. -/
theorem adjoint_inv_apply {A : Type} [CommRing A] [Algebra F A] (g : Lie.AffinePoints G A)
    (x : Additive (lieKernel G A)) : adjoint G A g⁻¹ (adjoint G A g x) = x := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

/-- A point of the Kostant slice of a Galois-compatible pinning whose adjoint orbit in
`Lie(G)(K)` is stable under `σ` is fixed by `σ`. -/
theorem slice_fixed (hS : GaloisKostantSliceStatement.{0}) (D : GaloisCompatiblePinningData F K G)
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
    rw [adjoint_mul_apply, adjoint_mul_apply, hn, hg₁, ← hg, adjoint_inv_apply]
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
  rw [adjoint_transfer hconj'] at hχeq
  have heq : Lie.baseChangeGaloisEquiv F K G σ Y = Y :=
    slice_eq hε (hS F K G D hc σ Y hY) hY hχeq.symm
  rw [hσY, LinearEquiv.symm_apply_eq] at heq
  exact heq

/-- The coefficient action of `σ` on `Lie(G)(K)` read through `Lie(G_K)(K)`. -/
theorem kernelBaseChange_galois (σ : K ≃ₐ[F] K) (x : Additive (lieKernel G_K K)) :
    Lie.kernelBaseChangeLinearEquiv F K G K (Lie.baseChangeGaloisEquiv F K G σ x) =
      lieKernelMapLinear G σ.toAlgHom (Lie.kernelBaseChangeLinearEquiv F K G K x) := by
  rw [Lie.baseChangeGaloisEquiv_apply, LinearEquiv.apply_symm_apply]

/-- If the `G(K)`-orbit of `Z` is stable under `σ`, so is the orbit of every conjugate of
`Z`. -/
theorem galois_conj {σ : K ≃ₐ[F] K} {Z Y : Additive (lieKernel G K)} {g : Lie.AffinePoints G K}
    (hσ : ∃ h : Lie.AffinePoints G K, adjoint G K h (lieKernelMapLinear G σ.toAlgHom Z) = Z)
    (hg : adjoint G K g Z = Y) :
    ∃ c : Lie.AffinePoints G K, adjoint G K c Y = lieKernelMapLinear G σ.toAlgHom Y := by
  obtain ⟨h, hh⟩ := hσ
  have hz : adjoint G K h⁻¹ Z = lieKernelMapLinear G σ.toAlgHom Z := by
    conv_lhs => rw [← hh]
    exact adjoint_inv_apply h _
  refine ⟨Lie.affineMap G σ.toAlgHom g * h⁻¹ * g⁻¹, ?_⟩
  rw [← hg, adjoint_naturality, adjoint_mul_apply, adjoint_mul_apply, adjoint_inv_apply, hz]

/-- A Galois-stable regular toral orbit has a rational point, given Galois-compatible pinnings
over an algebraic closure and the Galois stability of their Kostant slices. -/
theorem exists_rational [CharZero F] [IsAlgClosure F K] [LocallyOfFiniteType G.X.hom]
    (hP : QuasiSplitClosurePinningStatement.{0}) (hS : GaloisKostantSliceStatement.{0})
    (hq : IsQuasiSplit G) (d : GaloisPinningData F K G)
    (t : lieKernel d.toSplitPinning.torus.toGrp K)
    (hreg : ∀ i, (Lie.characterValue (d.rootDatum.root i) t.val : DualNumber K).snd ≠ 0)
    (hstab : ∀ σ : K ≃ₐ[F] K, ∃ g : Lie.AffinePoints G K,
      adjoint G K g (lieKernelMapLinear G σ.toAlgHom
        (Lie.kernelBaseChangeLinearEquiv F K G K (toralVector d.toSplitPinning t))) =
        Lie.kernelBaseChangeLinearEquiv F K G K (toralVector d.toSplitPinning t)) :
    ∃ (Y : Additive (lieKernel G F)) (g : Lie.AffinePoints G K),
      adjoint G K g (lieKernelMapLinear G (Algebra.ofId F K) Y) =
        Lie.kernelBaseChangeLinearEquiv F K G K (toralVector d.toSplitPinning t) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  have hK : ringChar K = 0 := ringChar.eq_zero
  obtain ⟨D⟩ := hP F K G hq
  let p := D.pinning
  have hc : GoodCharacteristic K p.base := Or.inl hK
  obtain ⟨e, he, _⟩ := chevalleyRestriction K G_K p hc
  let χ := characteristicMapOf p e
  have hχ : IsCharacteristicMap p χ := ⟨e, he, rfl⟩
  obtain ⟨ε, hε, _⟩ := kostantSection K G_K p hc χ hχ
  let b := Lie.adjointAction G_K
  have hb : Lie.RepresentsAdjoint G_K b := Lie.adjointAction_act_vectorPoints G_K
  have ho := (regularOrbit K G_K p hc b hb χ hχ ε hε).2
  let Z' := toralVector d.toSplitPinning t
  have hZ : Set.range (Lie.vectorPoints G_K K Z').left ⊆ lieRegular p b := by
    rw [lieRegular_eq p d.toSplitPinning b]
    exact toralVector_range_subset d.toSplitPinning (Or.inl hK) b hb t hreg
  -- The point of the Kostant slice with the characteristic of `Z'`.
  obtain ⟨Y, hYdef⟩ := (Lie.vectorPoints G_K K).surjective ((Lie.vectorPoints G_K K Z' ≫ χ) ≫ ε)
  have hYχ : Lie.vectorPoints G_K K Y ≫ χ = Lie.vectorPoints G_K K Z' ≫ χ := by
    rw [hYdef, Category.assoc, hε.1, Category.comp_id]
  have hY : InKostantSlice p Y := (hε.2 K Y).mpr (by rw [hYχ, hYdef])
  have hYreg : Set.range (Lie.vectorPoints G_K K Y).left ⊆ lieRegular p b := by
    rw [hYdef]
    rintro _ ⟨s, rfl⟩
    exact ho.range_section ⟨_, rfl⟩
  obtain ⟨g, hg⟩ := ho.adjoint_conjugate hb hχ hε Z' Y hZ hYreg hYχ.symm
  -- Transport to `Lie(G)(K)`.
  let Zg := Lie.kernelBaseChangeLinearEquiv F K G K Z'
  let Yg := Lie.kernelBaseChangeLinearEquiv F K G K Y
  let gG := Lie.affineBaseChangeEquiv F K G K g
  have hgG : adjoint G K gG Zg = Yg := by
    rw [← Lie.kernelBaseChangeLinearEquiv_adjoint, hg]
  -- `Y` is fixed by every `σ`.
  have hfix : ∀ σ : K ≃ₐ[F] K, lieKernelMapLinear G σ.toAlgHom Yg = Yg := by
    intro σ
    obtain ⟨c, hc'⟩ := galois_conj (hstab σ) hgG
    have hσY : adjoint G_K K ((Lie.affineBaseChangeEquiv F K G K).symm c) Y =
        Lie.baseChangeGaloisEquiv F K G σ Y := by
      apply adjoint_transfer
      rw [kernelBaseChange_galois]
      exact hc'
    have hsl : InKostantSlice p (Lie.baseChangeGaloisEquiv F K G σ Y) := hS F K G D hc σ Y hY
    have hσχ : Lie.vectorPoints G_K K (Lie.baseChangeGaloisEquiv F K G σ Y) ≫ χ =
        Lie.vectorPoints G_K K Y ≫ χ := by
      rw [← hσY, hχ.adjoint_eq]
    have hσ : Lie.baseChangeGaloisEquiv F K G σ Y = Y := by
      apply (Lie.vectorPoints G_K K).injective
      rw [← (hε.2 K _).mp hsl, ← (hε.2 K _).mp hY, hσχ]
    rw [← kernelBaseChange_galois, hσ]
  obtain ⟨Y₀, hY₀⟩ := Lie.exists_lieKernelMapLinear_eq_of_fixed F K G ⟨Yg, hfix⟩
  have hY₀' : lieKernelMapLinear G (Algebra.ofId F K) Y₀ = Yg := hY₀
  refine ⟨Y₀, gG⁻¹, ?_⟩
  rw [hY₀', ← hgG, adjoint_inv_apply]

end Galois

/-- The statement follows from Galois-compatible pinnings over an algebraic closure and the
Galois stability of their Kostant slices. -/
theorem quasiSplitRegularLieOrbitRational_of (hP : QuasiSplitClosurePinningStatement.{0})
    (hS : GaloisKostantSliceStatement.{0}) : QuasiSplitRegularLieOrbitRationalStatement := by
  intro F K _ _ _ _ _ G _ _ hq d t hreg hstab
  exact exists_rational hP hS hq d t hreg hstab

/-- Kottwitz 1999, §4.3: for a quasi-split group in characteristic zero, a regular toral Lie
orbit over the algebraic closure that is stable under `Aut(K/F)` has an `F`-rational point. -/
theorem quasiSplitRegularLieOrbitRational : QuasiSplitRegularLieOrbitRationalStatement :=
  quasiSplitRegularLieOrbitRational_of GroupScheme.quasiSplitClosurePinning
    GroupScheme.galoisKostantSlice

end Langlands.Endoscopy.Weighted.QuasiSplitRegularLieOrbitProof

namespace Langlands.Endoscopy.Weighted

open GroupScheme LocalDuality
open QuasiSplitRegularLieOrbitProof (toral_mem_lieRegular lieRegular_eq slice_conjugate slice_fixed)

/-- Rational points of Galois-stable regular toral Lie orbits of quasi-split groups, from the
existence of Galois-compatible pinnings over an algebraic closure and the Galois stability of
their Kostant slices. -/
theorem quasiSplitRegularLieOrbitRational_of
    (hP : QuasiSplitClosurePinningStatement.{0}) (hS : GaloisKostantSliceStatement.{0}) :
    QuasiSplitRegularLieOrbitRationalStatement := by
  intro F K _ _ _ _ _ G _ _ hG d t ht hstable
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hK : ringChar K = 0 := ringChar.eq_zero
  obtain ⟨D⟩ := hP F K G hG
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
      slice_fixed hS D hcp hχ hε hY hgG σ (hstable σ)⟩
  exact ⟨Y₀, Lie.affineBaseChangeEquiv F K G K g, by rw [hY₀]; exact hgG⟩

/-- Rational points of Galois-stable regular toral Lie orbits of quasi-split groups in
characteristic zero (Kottwitz, *Transfer factors for Lie algebras*, §4.3). -/
theorem quasiSplitRegularLieOrbitRational : QuasiSplitRegularLieOrbitRationalStatement :=
  quasiSplitRegularLieOrbitRational_of GroupScheme.quasiSplitClosurePinning
    GroupScheme.galoisKostantSlice

end Langlands.Endoscopy.Weighted
