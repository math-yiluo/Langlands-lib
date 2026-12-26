import Langlands.Stabilization.Elliptic.GlobalTateNakayamaLevel
import Langlands.Stabilization.Elliptic.AdelicTorusDescent
import Langlands.Stabilization.Elliptic.GeometricAdeleGalois
import Langlands.GroupScheme.IntegralModel.LieLatticeDescent
import Langlands.GroupScheme.Torus.Geometry
import Langlands.Algebra.BrauerComparison.SeparableRestriction
import Langlands.ClassFieldTheory.Local.FiniteTowerCohomology
import Langlands.GroupScheme.Rational.LocalTorusH1FinitenessProof

/-! # Idele classes tensor cocharacters as fixed points of the adelic quotient

Let `E ⊆ F̄` be a finite extension of `F` splitting the torus `T`. Evaluation identifies
`C_E ⊗ X_*(T)` with the points of `T(Ā)/T(F̄)` fixed by `Gal(F̄/E)`: the evaluation map is
injective, and when `E/F` is Galois every fixed point lies in its image. Injectivity uses
that an element of `E ⊗ A_F` which is constant in `F̄ ⊗ A_F` is constant already in
`E ⊗ A_F`. The image statement uses Hilbert's Theorem 90 for the split torus over `E`. -/

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct MonoidalCategory

namespace Langlands.Stabilization.Elliptic.GlobalTateNakayama

open Global GroupScheme Endoscopy Endoscopy.LocalDuality ClassFieldTheory.Global
open TensorGaloisPoint TorusTransfer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] relativeIdeleAction relativeIdeleClassAction

section Constants

variable (F : Type) [Field F] [NumberField F]
  (E : Type) [Field E] [Algebra F E]
  [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]

/-- An element of `E ⊗ A_F` that is constant in `F̄ ⊗ A_F` is constant in `E ⊗ A_F`. -/
theorem upRing_mem_range (b : E ⊗[F] Adeles F)
    (h : AdelicLocalization.upRing F E b ∈ Set.range
      (Algebra.TensorProduct.includeLeft : AlgebraicClosure F →ₐ[F]
        AlgebraicClosure F ⊗[F] Adeles F)) :
    b ∈ Set.range (Algebra.TensorProduct.includeLeft : E →ₐ[F] E ⊗[F] Adeles F) := by
  have : IsGalois E (AlgebraicClosure F) := IsGalois.tower_top_of_isGalois F E _
  obtain ⟨c, hc⟩ := h
  have hinj : Function.Injective (Algebra.TensorProduct.includeLeft :
      AlgebraicClosure F →ₐ[F] AlgebraicClosure F ⊗[F] Adeles F) :=
    Algebra.TensorProduct.includeLeft_injective (AdeleRing.algebraMap_injective (𝓞 F) F)
  have hup (σ : Gal(AlgebraicClosure F/E)) (z : E ⊗[F] Adeles F) :
      coefficientConjugate F (AlgebraicClosure F) (Adeles F) (σ.restrictScalars F)
        (AdelicLocalization.upRing F E z) = AdelicLocalization.upRing F E z := by
    induction z using TensorProduct.inductionOn with
    | tmul a v =>
      change coefficientConjugate F (AlgebraicClosure F) (Adeles F) (σ.restrictScalars F)
        (algebraMap E (AlgebraicClosure F) a ⊗ₜ[F] v) = algebraMap E (AlgebraicClosure F) a ⊗ₜ[F] v
      rw [coefficientConjugate_tmul]
      exact congrArg (fun w => w ⊗ₜ[F] v) (σ.commutes a)
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hfix (σ : Gal(AlgebraicClosure F/E)) : σ c = c := by
    apply hinj
    have h1 := hup σ b
    rw [← hc] at h1
    change coefficientConjugate F (AlgebraicClosure F) (Adeles F) (σ.restrictScalars F)
      (c ⊗ₜ[F] 1) = c ⊗ₜ[F] 1 at h1
    rw [coefficientConjugate_tmul] at h1
    exact h1
  obtain ⟨e, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed c).mpr hfix
  refine ⟨e, AdelicLocalization.upRing_injective F E ?_⟩
  rw [← hc]
  rfl

end Constants

section Hilbert90

open ClassFieldTheory.Local GaloisPoint

universe u

variable (F E K : Type u) [Field F] [Field E] [Field K]
  [Algebra F E] [Algebra F K] [Algebra E K] [IsScalarTower F E K]
  [IsGalois F E] [IsGalois E K]

/-- Hilbert's Theorem 90 for a torus split over `E`, on the kernel of restriction to `E`,
for a locally constant function that is a cocycle on that kernel. -/
theorem kernel_coboundary (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    (hG : IsSplitTorus (GaloisPointComparison.baseChanged F E G))
    (c : Gal(K/F) → G.affinePoints (CommAlgCat.of F K)) (hc : IsLocallyConstant c)
    (hcoc : ∀ σ τ : Gal(K/F), σ.restrictNormal E = 1 → τ.restrictNormal E = 1 →
      c (σ * τ) = c σ * σ • c τ) :
    ∃ b : G.affinePoints (CommAlgCat.of F K),
      ∀ σ : Gal(K/F), σ.restrictNormal E = 1 → c σ = b⁻¹ * σ • b := by
  let S := GaloisPointComparison.baseChanged F E G
  have : IsAffine S.X.left := by
    change IsAffine (Limits.pullback G.X.hom (GaloisPointComparison.baseMap F E))
    infer_instance
  let e := GaloisPointComparison.coefficientBaseChangeEquiv F E K G
  have he (σ : Gal(K/E)) (x : S.affinePoints (CommAlgCat.of E K)) :
      e (conjugate E K S σ x) = (σ.restrictScalars F) • e x :=
    GaloisPointComparison.coefficientBaseChangeEquiv_conjugate F E K G σ x
  have hker (σ : Gal(K/E)) : (σ.restrictScalars F).restrictNormal E = 1 :=
    ((towerRestrictionKernelEquiv F E K).symm σ).2
  let d (σ : Gal(K/E)) := e.symm (c (σ.restrictScalars F))
  have hd (σ τ : Gal(K/E)) : d (σ * τ) = d σ * conjugate E K S σ (d τ) := by
    apply e.injective
    rw [map_mul, he]
    simp only [d, MulEquiv.apply_symm_apply]
    exact hcoc (σ.restrictScalars F) (τ.restrictScalars F) (hker σ) (hker τ)
  have hlc : IsLocallyConstant d :=
    (hc.comp_continuous (BrauerComparison.krullRestrictScalars F E K).continuous).comp e.symm
  have h1 : d 1 = 1 := by
    apply mul_left_cancel (a := d 1)
    simpa only [one_mul, GaloisPoint.conjugate_one, mul_one] using (hd 1 1).symm
  obtain ⟨L, hL, hsub⟩ := (krullTopology_mem_nhds_one_iff E K _).mp
    ((hlc.isOpen_fiber 1).mem_nhds h1)
  obtain ⟨a, ha⟩ := GroupScheme.TorusH1.split_coboundary_of_finite S hG d hd
    ⟨L, hL, fun _ hσ => hsub hσ⟩
  refine ⟨e a, fun σ hσ => ?_⟩
  let τ := towerRestrictionKernelEquiv F E K ⟨σ, hσ⟩
  have h := congrArg e (ha τ)
  rw [map_mul, map_inv, he, show d τ = e.symm (c σ) from rfl, MulEquiv.apply_symm_apply] at h
  exact h

end Hilbert90

variable (F : Type) [Field F] [NumberField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))
  (E : Type) [Field E] [NumberField E] [Algebra F E]

/-- Inverse of the tensor description of ideles. -/
def untensorUnit : (E ⊗[F] Adeles F)ˣ →* Ideles E :=
  Units.map (numberFieldAdeleTensorEquiv F E).toAlgHom.toMonoidHom

theorem untensorUnit_tensorUnit (b : Ideles E) : untensorUnit F E (tensorUnit F E b) = b := by
  apply Units.ext
  exact (numberFieldAdeleTensorEquiv F E).apply_symm_apply b.val

theorem tensorUnit_untensorUnit (u : (E ⊗[F] Adeles F)ˣ) :
    tensorUnit F E (untensorUnit F E u) = u := by
  apply Units.ext
  exact (numberFieldAdeleTensorEquiv F E).symm_apply_apply u.val

/-- The class of the idele attached to a unit of `E ⊗ A_F`. -/
def unitClass : Additive (E ⊗[F] Adeles F)ˣ →+ classRep F E :=
  AddMonoidHom.mk' (fun u => Additive.ofMul
    (QuotientGroup.mk (untensorUnit F E u.toMul) : IdeleClassGroup (𝓞 E) E)) (by
      intro u v
      rw [toMul_add, map_mul, QuotientGroup.mk_mul]
      rfl)

theorem unitClass_apply (u : (E ⊗[F] Adeles F)ˣ) :
    Additive.toMul (unitClass F E (Additive.ofMul u)) =
      QuotientGroup.mk (untensorUnit F E u) := rfl

/-- Units of `E ⊗ A_F` tensor cocharacters, sent to idele classes tensor cocharacters. -/
def coordClass : Additive (E ⊗[F] Adeles F)ˣ ⊗[ULift.{0} ℤ] lattice F T E →+ tensorRep F T E :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun u => AddMonoidHom.mk'
      (fun x => (unitClass F E u : classRep F E) ⊗ₜ (x : latRep F T E))
      (fun x y => TensorProduct.tmul_add _ _ _)) (by
        intro u v
        ext x
        change (unitClass F E (u + v) : classRep F E) ⊗ₜ (x : latRep F T E) =
          (unitClass F E u : classRep F E) ⊗ₜ (x : latRep F T E) +
            (unitClass F E v : classRep F E) ⊗ₜ (x : latRep F T E)
        rw [map_add, TensorProduct.add_tmul])) (by
    intro r u x
    have h1 : r • u = r.down • u := Int.cast_smul_eq_zsmul Tate.IntegralScalar.{0} r.down u
    have h2 : r • x = r.down • x := Int.cast_smul_eq_zsmul Tate.IntegralScalar.{0} r.down x
    rw [h1, h2, map_zsmul, map_zsmul, AddMonoidHom.zsmul_apply])

theorem coordClass_tmul (u : Additive (E ⊗[F] Adeles F)ˣ) (x : lattice F T E) :
    coordClass F T E (u ⊗ₜ x) = (unitClass F E u : classRep F E) ⊗ₜ (x : latRep F T E) := rfl

variable (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)
  [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]

theorem evalTensor_tmul_lattice (c : classRep F E) (x : lattice F T E) (b : Ideles E)
    (hc : Additive.toMul c = QuotientGroup.mk b) :
    evalTensor F T E hs (c ⊗ₜ (x : latRep F T E)) =
      Additive.ofMul (adelicEvaluation F T E x b) :=
  evalTensor_tmul_mk F T E hs c x b hc

/-- Points of `T` over `E ⊗ A_F`, sent to idele classes tensor cocharacters. -/
def pointClass : Additive (AdelicLocalization.AP F E T) →+ tensorRep F T E :=
  (coordClass F T E).comp
    (AdelicLocalization.evalEquiv F E T (E ⊗[F] Adeles F) hs).symm.toAddEquiv.toAddMonoidHom

omit [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)] in
theorem pointClass_evalEquiv (s : Additive (E ⊗[F] Adeles F)ˣ ⊗[ULift.{0} ℤ] lattice F T E) :
    pointClass F T E hs (AdelicLocalization.evalEquiv F E T (E ⊗[F] Adeles F) hs s) =
      coordClass F T E s := by
  show coordClass F T E ((AdelicLocalization.evalEquiv F E T (E ⊗[F] Adeles F) hs).symm
    (AdelicLocalization.evalEquiv F E T (E ⊗[F] Adeles F) hs s)) = coordClass F T E s
  rw [LinearEquiv.symm_apply_apply]

/-- Evaluation of the class of a point is the point modulo diagonal points. -/
theorem evalTensor_coordClass (s : Additive (E ⊗[F] Adeles F)ˣ ⊗[ULift.{0} ℤ] lattice F T E) :
    evalTensor F T E hs (coordClass F T E s) = Additive.ofMul
      (QuotientGroup.mk' (geometricDiagonal F T.toGrp).range (AdelicLocalization.up F E T
        (Additive.toMul (AdelicLocalization.evalEquiv F E T (E ⊗[F] Adeles F) hs s)))) := by
  induction s using TensorProduct.inductionOn with
  | tmul u x =>
    obtain ⟨u, rfl⟩ := Additive.ofMul.surjective u
    rw [coordClass_tmul, evalTensor_tmul_lattice F T E hs _ _ (untensorUnit F E u)
      (unitClass_apply F E u), AdelicLocalization.evalEquiv_tmul, toMul_ofMul,
      ← evaluate_mod, evaluate_apply, tensorUnit_untensorUnit]
    rfl
  | add s t hs' ht' =>
    rw [map_add, map_add, hs', ht', map_add, toMul_add, map_mul, map_mul, ofMul_mul]

theorem evalTensor_pointClass (y : AdelicLocalization.AP F E T) :
    evalTensor F T E hs (pointClass F T E hs (Additive.ofMul y)) = Additive.ofMul
      (QuotientGroup.mk' (geometricDiagonal F T.toGrp).range (AdelicLocalization.up F E T y)) := by
  obtain ⟨s, hs'⟩ := (AdelicLocalization.evalEquiv F E T (E ⊗[F] Adeles F) hs).surjective
    (Additive.ofMul y)
  rw [← hs', pointClass_evalEquiv, evalTensor_coordClass, hs', toMul_ofMul]

/-- Every idele class tensor cocharacter is the class of a point over `E ⊗ A_F`. -/
theorem pointClass_surjective (t : tensorRep F T E) :
    ∃ y : AdelicLocalization.AP F E T, pointClass F T E hs (Additive.ofMul y) = t := by
  induction t using TensorProduct.inductionOn with
  | tmul c x =>
    obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (Additive.toMul c)
    refine ⟨Additive.toMul (AdelicLocalization.evalEquiv F E T (E ⊗[F] Adeles F) hs
      (Additive.ofMul (tensorUnit F E b) ⊗ₜ x)), ?_⟩
    rw [ofMul_toMul, pointClass_evalEquiv, coordClass_tmul]
    congr 1
    change Additive.ofMul (QuotientGroup.mk (untensorUnit F E (tensorUnit F E b)) :
      IdeleClassGroup (𝓞 E) E) = c
    rw [untensorUnit_tensorUnit, hb]
    rfl
  | add s t hs' ht' =>
    obtain ⟨y, rfl⟩ := hs'
    obtain ⟨z, rfl⟩ := ht'
    exact ⟨y * z, by rw [ofMul_mul, map_add]⟩

/-- Points of `T` over `E`, in tensor coordinates, have trivial class. -/
theorem pointClass_const_evalEquiv (s : Additive Eˣ ⊗[ULift.{0} ℤ] lattice F T E) :
    pointClass F T E hs (Additive.ofMul (Lie.affineMap T.toGrp
      (Algebra.TensorProduct.includeLeft : E →ₐ[F] E ⊗[F] Adeles F)
      (Additive.toMul (AdelicLocalization.evalEquiv F E T E hs s)))) = 0 := by
  induction s using TensorProduct.inductionOn with
  | tmul u x =>
    obtain ⟨u, rfl⟩ := Additive.ofMul.surjective u
    rw [AdelicLocalization.evalEquiv_tmul, toMul_ofMul]
    have hnat := WeilGm.cocharacterValue_naturality F E T (CommGroupScheme.groupHom x)
      (Algebra.TensorProduct.includeLeft (R := F) (S := E) (A := E) (B := Adeles F)) u
    have hres : (Algebra.TensorProduct.includeLeft (R := F) (S := E) (A := E)
        (B := Adeles F)).restrictScalars F =
        (Algebra.TensorProduct.includeLeft : E →ₐ[F] E ⊗[F] Adeles F) := by
      apply AlgHom.ext
      intro a
      rfl
    rw [hres] at hnat
    rw [← hnat, ← toMul_ofMul (WeilGm.cocharacterValue F E T (CommGroupScheme.groupHom x)
      (E ⊗[F] Adeles F) _), ofMul_toMul, ← AdelicLocalization.evalEquiv_tmul F E T (E ⊗[F] Adeles F) hs,
      pointClass_evalEquiv, coordClass_tmul]
    have hu : unitClass F E (Additive.ofMul (Units.map (Algebra.TensorProduct.includeLeft
        (R := F) (S := E) (A := E) (B := Adeles F)).toMonoidHom u)) = 0 := by
      change Additive.ofMul (QuotientGroup.mk (untensorUnit F E (Units.map
        (Algebra.TensorProduct.includeLeft (R := F) (S := E) (A := E)
          (B := Adeles F)).toMonoidHom u)) : IdeleClassGroup (𝓞 E) E) = Additive.ofMul 1
      rw [← tensorUnit_unitEmbedding, untensorUnit_tensorUnit]
      exact congrArg Additive.ofMul ((QuotientGroup.eq_one_iff _).mpr ⟨u, rfl⟩)
    rw [hu, TensorProduct.zero_tmul]
  | add s t hs' ht' =>
    rw [map_add (AdelicLocalization.evalEquiv F E T E hs), toMul_add, map_mul, ofMul_mul,
      map_add, hs', ht', add_zero]

/-- Points of `T` over `E` have trivial class. -/
theorem pointClass_const (p : Lie.AffinePoints T.toGrp E) :
    pointClass F T E hs (Additive.ofMul (Lie.affineMap T.toGrp
      (Algebra.TensorProduct.includeLeft : E →ₐ[F] E ⊗[F] Adeles F) p)) = 0 := by
  obtain ⟨s, hs'⟩ := (AdelicLocalization.evalEquiv F E T E hs).surjective (Additive.ofMul p)
  have hp : p = Additive.toMul (AdelicLocalization.evalEquiv F E T E hs s) := by
    rw [hs']; rfl
  rw [hp]
  exact pointClass_const_evalEquiv F T E hs s

theorem geometricDiagonal_injective [IsAffine T.toGrp.X.left] :
    Function.Injective (geometricDiagonal F T.toGrp) :=
  CocharacterDatum.affineMap_injective _
    (Algebra.TensorProduct.includeLeft_injective (AdeleRing.algebraMap_injective (𝓞 F) F))

/-- Evaluation of idele classes tensor cocharacters is injective. -/
theorem evalTensor_injective [IsAffine T.toGrp.X.left] :
    Function.Injective (evalTensor F T E hs) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨y, rfl⟩ := pointClass_surjective F T E hs t
  rw [evalTensor_pointClass] at ht
  have hmem : AdelicLocalization.up F E T y ∈ (geometricDiagonal F T.toGrp).range := by
    rw [← QuotientGroup.eq_one_iff (N := (geometricDiagonal F T.toGrp).range)]
    exact Additive.ofMul.injective ht
  obtain ⟨p, hp⟩ := hmem
  obtain ⟨p₀, rfl⟩ := Lie.exists_affineMap_eq_of_affineMap_eq T.toGrp
    (Algebra.TensorProduct.includeLeft : E →ₐ[F] E ⊗[F] Adeles F)
    (Algebra.TensorProduct.includeLeft_injective (AdeleRing.algebraMap_injective (𝓞 F) F))
    (AdelicLocalization.upRing F E)
    (Algebra.TensorProduct.includeLeft : AlgebraicClosure F →ₐ[F]
      AlgebraicClosure F ⊗[F] Adeles F)
    (upRing_mem_range F E) hp.symm
  exact pointClass_const F T E hs p₀

/-- Galois conjugation commutes with the diagonal embedding of `F̄`-points. -/
theorem conjugate_diagonal (σ : Gal(AlgebraicClosure F/F))
    (x : Lie.AffinePoints T.toGrp (AlgebraicClosure F)) :
    TensorGaloisPoint.conjugate F (AlgebraicClosure F) (Adeles F) T.toGrp σ
        (geometricDiagonal F T.toGrp x) =
      geometricDiagonal F T.toGrp (Lie.affineMap T.toGrp σ.toAlgHom x) := by
  unfold geometricDiagonal TensorGaloisPoint.conjugate
  rw [← Lie.affineMap_comp, ← Lie.affineMap_comp]
  congr 1

/-- A point of `T(Ā)/T(F̄)` fixed by `Gal(F̄/E)` is the evaluation of an idele class tensor
cocharacter, when `E/F` is Galois and `T` splits over `E`. -/
theorem exists_evalTensor_eq [IsGalois F E] (hT : IsTorus T.toGrp) (m : TorusAdeleQuotient F T)
    (hm : ∀ σ : Gal(AlgebraicClosure F/F), σ.restrictNormal E = 1 → σ • m = m) :
    ∃ t, evalTensor F T E hs t = Additive.ofMul m := by
  have : IsAffine T.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ hT
  have : Smooth T.toGrp.X.hom := hT.smooth
  have : IsGalois E (AlgebraicClosure F) := IsGalois.tower_top_of_isGalois F E _
  obtain ⟨P, rfl⟩ := QuotientGroup.mk'_surjective (geometricDiagonal F T.toGrp).range m
  have hlc := TensorGaloisPoint.conjugate_isLocallyConstant F (AlgebraicClosure F) (Adeles F)
    T.toGrp P
  classical
  let g : OverAdeles F T.toGrp → Lie.AffinePoints T.toGrp (AlgebraicClosure F) := fun Q =>
    if h : P⁻¹ * Q ∈ (geometricDiagonal F T.toGrp).range then h.choose else 1
  let c : Gal(AlgebraicClosure F/F) → Lie.AffinePoints T.toGrp (AlgebraicClosure F) :=
    fun σ => g (TensorGaloisPoint.conjugate F (AlgebraicClosure F) (Adeles F) T.toGrp σ P)
  have hclc : IsLocallyConstant c := hlc.comp g
  have hc (σ : Gal(AlgebraicClosure F/F)) (hσ : σ.restrictNormal E = 1) :
      geometricDiagonal F T.toGrp (c σ) =
        P⁻¹ * TensorGaloisPoint.conjugate F (AlgebraicClosure F) (Adeles F) T.toGrp σ P := by
    have h2 : QuotientGroup.mk' (geometricDiagonal F T.toGrp).range P =
        QuotientGroup.mk' (geometricDiagonal F T.toGrp).range
          (TensorGaloisPoint.conjugate F (AlgebraicClosure F) (Adeles F) T.toGrp σ P) :=
      (hm σ hσ).symm
    have h1 : P⁻¹ * TensorGaloisPoint.conjugate F (AlgebraicClosure F) (Adeles F) T.toGrp σ P ∈
        (geometricDiagonal F T.toGrp).range := QuotientGroup.eq.mp h2
    simp only [c, g, h1, ↓reduceDIte]
    exact h1.choose_spec
  have hcoc (σ τ : Gal(AlgebraicClosure F/F)) (hσ : σ.restrictNormal E = 1)
      (hτ : τ.restrictNormal E = 1) : c (σ * τ) = c σ * σ • c τ := by
    apply geometricDiagonal_injective F T
    have hστ : (σ * τ).restrictNormal E = 1 := by
      change (τ.trans σ).restrictNormal E = 1
      rw [AlgEquiv.restrictNormal_trans, hσ, hτ]
      rfl
    rw [map_mul, hc _ hστ, hc σ hσ, show σ • c τ = Lie.affineMap T.toGrp σ.toAlgHom (c τ) from rfl,
      ← conjugate_diagonal, hc τ hτ, map_mul, map_inv,
      TensorGaloisPoint.conjugate_mul]
    group
  obtain ⟨b, hb⟩ := kernel_coboundary F E (AlgebraicClosure F) T.toGrp hs c hclc hcoc
  let P' := P * (geometricDiagonal F T.toGrp b)⁻¹
  have hfix (σ : Gal(AlgebraicClosure F/E)) :
      AdelicLocalization.conj F (AlgebraicClosure F) T (σ.restrictScalars F) P' = P' := by
    have hσ : (σ.restrictScalars F).restrictNormal E = 1 :=
      ((ClassFieldTheory.Local.towerRestrictionKernelEquiv F E (AlgebraicClosure F)).symm σ).2
    have h1 := hc _ hσ
    rw [hb _ hσ, map_mul, map_inv,
      show (σ.restrictScalars F) • b = Lie.affineMap T.toGrp (σ.restrictScalars F).toAlgHom b
        from rfl, ← conjugate_diagonal] at h1
    change TensorGaloisPoint.conjugate F (AlgebraicClosure F) (Adeles F) T.toGrp
      (σ.restrictScalars F) (P * (geometricDiagonal F T.toGrp b)⁻¹) =
        P * (geometricDiagonal F T.toGrp b)⁻¹
    rw [map_mul, map_inv, ← mul_eq_of_eq_inv_mul h1.symm]
    group
  obtain ⟨y, hy⟩ := AdelicLocalization.fixed_point F E T P' hfix
  refine ⟨pointClass F T E hs (Additive.ofMul y), ?_⟩
  rw [evalTensor_pointClass, hy]
  congr 1
  rw [QuotientGroup.mk'_eq_mk']
  exact ⟨geometricDiagonal F T.toGrp b, ⟨b, rfl⟩, inv_mul_cancel_right P _⟩

end Langlands.Stabilization.Elliptic.GlobalTateNakayama
