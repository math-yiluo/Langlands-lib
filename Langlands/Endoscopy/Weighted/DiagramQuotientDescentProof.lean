import Langlands.Endoscopy.Weighted.DiagramQuotientDescent
import Langlands.Endoscopy.TransferFactor.TorusConjugationDescent
import Langlands.BruhatTits.IntegralModels.UnramifiedTwistedReductiveQuotientDescent
import Langlands.AlgebraicGeometry.PointTopology.RationalDensityExt
import Langlands.AlgebraicGeometry.PointTopology.SmoothSeparablyClosedDensity
import Langlands.AlgebraicGeometry.SmoothReducedBase
import Langlands.Endoscopy.Weighted.LeviCoverIndexProof
import Langlands.Endoscopy.Weighted.UnramifiedUnitLangProof

/-! # Descent of the torus quotient in an unramified diagram: proof -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel Pointwise

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison LocalGalois.Separable

universe u

namespace DiagramQuotientDescentProof

section Generic

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- On `K`-points, composing a rational point of `G_K` with `f` is `diagramExtensionPoints f`. -/
theorem basePoints_comp {G H : GroupScheme (Spec (CommRingCat.of F))}
    (f : baseChanged F K G ⟶ baseChanged F K H)
    (x : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
      ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X) :
    TransferFactor.basePoints F K H (x ≫ f.hom.hom) =
      diagramExtensionPoints f (TransferFactor.basePoints F K G x) := by
  rw [TransferFactor.basePoints_eq_baseChangeCoeffEquiv',
    TransferFactor.basePoints_eq_baseChangeCoeffEquiv']
  change _ = baseChangeCoeffEquiv F K H (rationalPoints.map f
    ((baseChangeCoeffEquiv F K G).symm (baseChangeCoeffEquiv F K G x)))
  rw [MulEquiv.symm_apply_apply, rationalPoints.map_apply]

/-- Every rational point of `G_K` is the descent transport of a rational point. -/
theorem exists_descentBasePoint_eq (G : GroupScheme (Spec (CommRingCat.of F)))
    (σ : K ≃ₐ[F] K)
    (p : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
      ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X) :
    ∃ p', descentBasePoint (algebraBaseMap F K) (galoisBaseMap F K σ)
      (galoisBaseMap_over F K σ) G p' = p := by
  refine ⟨(TransferFactor.basePoints F K G).symm
    (GaloisPoint.conjugate F K G σ⁻¹ (TransferFactor.basePoints F K G p)), ?_⟩
  apply (TransferFactor.basePoints F K G).injective
  rw [TransferFactor.basePoints_descentBasePoint, MulEquiv.apply_symm_apply,
    ← GaloisPoint.conjugate_mul, mul_inv_cancel, GaloisPoint.conjugate_one]

/-- An equivariant homomorphism commutes with descent transport of rational points. -/
theorem descentBasePoint_comp {G H : GroupScheme (Spec (CommRingCat.of F))}
    (f : baseChanged F K G ⟶ baseChanged F K H) (σ : K ≃ₐ[F] K)
    (hf : ∀ x : G.affinePoints (CommAlgCat.of F K),
      diagramExtensionPoints f (GaloisPoint.conjugate F K G σ x) =
        GaloisPoint.conjugate F K H σ (diagramExtensionPoints f x))
    (p : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
      ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X) :
    descentBasePoint (algebraBaseMap F K) (galoisBaseMap F K σ)
        (galoisBaseMap_over F K σ) H (p ≫ f.hom.hom) =
      descentBasePoint (algebraBaseMap F K) (galoisBaseMap F K σ)
        (galoisBaseMap_over F K σ) G p ≫ f.hom.hom := by
  apply (TransferFactor.basePoints F K H).injective
  rw [TransferFactor.basePoints_descentBasePoint, basePoints_comp, basePoints_comp,
    TransferFactor.basePoints_descentBasePoint]
  exact (hf _).symm

/-- The canonical descent comparison of a homomorphism `f` of base-changed groups sends the
descent transport of a point `p` to the descent transport of `p ≫ f`. -/
theorem descentBasePoint_comp_conj {B S : Scheme.{u}} (b : S ⟶ B) (a : S ⟶ S) (ha : a ≫ b = b)
    {G H : GroupScheme B}
    (f : (GroupScheme.baseChange b).obj G ⟶ (GroupScheme.baseChange b).obj H)
    (p : Over.mk (𝟙 S) ⟶ ((GroupScheme.baseChange b).obj G).X) :
    descentBasePoint b a ha G p ≫
        ((descentBaseChangeIso b a ha G).inv ≫ (GroupScheme.baseChange a).map f ≫
          (descentBaseChangeIso b a ha H).hom).hom.hom =
      descentBasePoint b a ha H (p ≫ f.hom.hom) := by
  have h1 : descentBasePoint b a ha G p ≫ (descentBaseChangeIso b a ha G).inv.hom.hom =
      baseChangeBasePoint a ((GroupScheme.baseChange b).obj G) p := by
    rw [Langlands.BruhatTits.IntegralModels.TwistedResidueFrobenius.descentBasePoint_eq,
      Category.assoc, ← Grp.comp_hom_hom, Iso.hom_inv_id, Grp.id_hom_hom, Category.comp_id]
  rw [Grp.comp_hom_hom, ← Category.assoc, h1]
  exact Langlands.BruhatTits.IntegralModels.TwistedResidueFrobenius.baseChangeBasePoint_comp_map
    a f (descentBaseChangeIso b a ha H).hom p

/-- Base change of a smooth group scheme along a field extension is smooth. -/
theorem smooth_baseChange (G : GroupScheme (Spec (CommRingCat.of F))) [Smooth G.X.hom] :
    Smooth ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom :=
  inferInstanceAs (Smooth (Limits.pullback.snd G.X.hom (algebraBaseMap F K)))

/-- Base change of a smooth group scheme along a field extension is reduced. -/
theorem isReduced_baseChange (G : GroupScheme (Spec (CommRingCat.of F))) [Smooth G.X.hom] :
    IsReduced ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.left :=
  have := smooth_baseChange (K := K) G
  Langlands.AlgebraicGeometry.SmoothReducedBase.isReduced_of_smooth_over_spec _ _
    ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom

/-- Base change of an affine group scheme is separated. -/
theorem isSeparated_baseChange (H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom H.X.hom] :
    IsSeparated ((GroupScheme.baseChange (algebraBaseMap F K)).obj H).X.hom :=
  inferInstanceAs (IsSeparated (Limits.pullback.snd H.X.hom (algebraBaseMap F K)))

/-- Compatibility of a homomorphism with the canonical descent isomorphisms, from equality of
underlying morphisms of schemes. -/
theorem compat_of_hom_hom {B S : Scheme.{u}} (b : S ⟶ B) (a : S ⟶ S) (ha : a ≫ b = b)
    {G H : GroupScheme B}
    (f : (GroupScheme.baseChange b).obj G ⟶ (GroupScheme.baseChange b).obj H)
    (h : ((descentBaseChangeIso b a ha G).inv ≫ (GroupScheme.baseChange a).map f ≫
          (descentBaseChangeIso b a ha H).hom).hom.hom = f.hom.hom) :
    (GroupScheme.baseChange a).map f ≫ (descentBaseChangeIso b a ha H).hom =
      (descentBaseChangeIso b a ha G).hom ≫ f := by
  rw [← Iso.inv_comp_eq]
  exact Grp.hom_ext _ _ h

/-- If descent transport is surjective on rational points and commutes with `f`, then the
canonical descent comparison of `f` agrees with `f` on rational points. -/
theorem point_comp_conj_eq {B S : Scheme.{u}} (b : S ⟶ B) (a : S ⟶ S) (ha : a ≫ b = b)
    {G H : GroupScheme B}
    (f : (GroupScheme.baseChange b).obj G ⟶ (GroupScheme.baseChange b).obj H)
    (hsurj : ∀ p, ∃ p', descentBasePoint b a ha G p' = p)
    (hf : ∀ p, descentBasePoint b a ha H (p ≫ f.hom.hom) = descentBasePoint b a ha G p ≫ f.hom.hom)
    (p : Over.mk (𝟙 S) ⟶ ((GroupScheme.baseChange b).obj G).X) :
    p ≫ ((descentBaseChangeIso b a ha G).inv ≫ (GroupScheme.baseChange a).map f ≫
          (descentBaseChangeIso b a ha H).hom).hom.hom = p ≫ f.hom.hom := by
  obtain ⟨p', rfl⟩ := hsurj p
  exact (descentBasePoint_comp_conj b a ha f p').trans (hf p')

/-- Compatibility of a homomorphism with the canonical descent isomorphisms over the spectrum
of a field, from density of rational points, surjectivity of descent transport, and
compatibility of `f` with descent transport. -/
theorem compat_of_dense {k : Type u} [Field k] {B : Scheme.{u}} (b : Spec (CommRingCat.of k) ⟶ B)
    (a : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k)) (ha : a ≫ b = b)
    {G H : GroupScheme B}
    [IsReduced ((GroupScheme.baseChange b).obj G).X.left]
    [IsSeparated ((GroupScheme.baseChange b).obj H).X.hom]
    (hX : Langlands.AlgebraicGeometry.PointTopology.HasDenseRationalPoints k
      ((GroupScheme.baseChange b).obj G).X)
    (f : (GroupScheme.baseChange b).obj G ⟶ (GroupScheme.baseChange b).obj H)
    (hsurj : ∀ p, ∃ p', descentBasePoint b a ha G p' = p)
    (hf : ∀ p, descentBasePoint b a ha H (p ≫ f.hom.hom) = descentBasePoint b a ha G p ≫ f.hom.hom) :
    (GroupScheme.baseChange a).map f ≫ (descentBaseChangeIso b a ha H).hom =
      (descentBaseChangeIso b a ha G).hom ≫ f :=
  compat_of_hom_hom b a ha f
    (Langlands.AlgebraicGeometry.PointTopology.hom_ext_of_denseRationalPoints hX
      (point_comp_conj_eq b a ha f hsurj hf))

/-- Galois compatibility of a homomorphism over a separable closure, from its compatibility
with descent transport of rational points. -/
theorem compat_of_points [IsSepClosed K] {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] [Smooth G.X.hom] (σ : K ≃ₐ[F] K)
    (f : (GroupScheme.baseChange (algebraBaseMap F K)).obj G ⟶
      (GroupScheme.baseChange (algebraBaseMap F K)).obj H)
    (hf : ∀ p, descentBasePoint (algebraBaseMap F K) (galoisBaseMap F K σ)
        (galoisBaseMap_over F K σ) H (p ≫ f.hom.hom) =
      descentBasePoint (algebraBaseMap F K) (galoisBaseMap F K σ)
        (galoisBaseMap_over F K σ) G p ≫ f.hom.hom) :
    (GroupScheme.baseChange (galoisBaseMap F K σ)).map f ≫
        (descentBaseChangeIso (algebraBaseMap F K) (galoisBaseMap F K σ)
          (galoisBaseMap_over F K σ) H).hom =
      (descentBaseChangeIso (algebraBaseMap F K) (galoisBaseMap F K σ)
        (galoisBaseMap_over F K σ) G).hom ≫ f := by
  have := smooth_baseChange (K := K) G
  have := isReduced_baseChange (K := K) G
  have := isSeparated_baseChange (K := K) H
  exact compat_of_dense (algebraBaseMap F K) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ)
    (Langlands.AlgebraicGeometry.PointTopology.hasDenseRationalPoints_of_smooth_of_isSepClosed
      K _) f (exists_descentBasePoint_eq G σ) hf

/-- A homomorphism over a separable closure whose action on `K`-points commutes with every
Galois automorphism descends to a homomorphism over the ground field. -/
theorem exists_hom_of_equivariant [IsSepClosure F K]
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [Smooth G.X.hom]
    (f : baseChanged F K G ⟶ baseChanged F K H)
    (hf : ∀ (ρ : K ≃ₐ[F] K) (x : G.affinePoints (CommAlgCat.of F K)),
      diagramExtensionPoints f (GaloisPoint.conjugate F K G ρ x) =
        GaloisPoint.conjugate F K H ρ (diagramExtensionPoints f x)) :
    ∃ f₀ : G ⟶ H, (GroupScheme.baseChange (algebraBaseMap F K)).map f₀ = f := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have : IsGalois F K := IsSepClosure.isGalois
  exact Descent.GaloisHom.exists_hom f fun σ =>
    compat_of_points σ f (descentBasePoint_comp f σ (hf σ))

end Generic

section Abstract

variable {Γ XS XT XB XU XG XH : Type*} [Group Γ] [Group XS] [Group XT] [Group XB] [Group XU]
  [Group XG] [Group XH] [MulDistribMulAction Γ XS] [MulDistribMulAction Γ XT]
  [MulDistribMulAction Γ XB] [MulDistribMulAction Γ XU] [MulDistribMulAction Γ XG]
  [MulDistribMulAction Γ XH]

/-- A group element acts on a conjugate by acting on each factor. -/
theorem smul_conj (ρ : Γ) (g x : XG) : ρ • (g * x * g⁻¹) = (ρ • g) * (ρ • x) * (ρ • g)⁻¹ := by
  rw [smul_mul', smul_mul', smul_inv']

omit [MulDistribMulAction Γ XU] in
/-- The Frobenius step: the twisted Frobenius relation between the quotient and the two
conjugations makes `d⁻¹ ∘ q ∘ c` commute with `σ`. -/
theorem frobenius_step (sK : XS →* XG) (tK : XT →* XG) (bK : XB →* XH) (uK : XU →* XH)
    (c : XS →* XT) (d : XB ≃* XU) (q : XT →* XU) (g : XG) (h : XH) (σ : Γ)
    (hs : ∀ a, sK (σ • a) = σ • sK a) (ht : ∀ x, tK (σ • x) = σ • tK x)
    (hb : ∀ x, bK (σ • x) = σ • bK x) (hbi : Function.Injective bK)
    (hc : ∀ a, tK (c a) = g * sK a * g⁻¹) (hd : ∀ x, uK (d x) = h * bK x * h⁻¹)
    (hfrob : ∀ x y, tK y = MulAut.conj (g * (σ • g)⁻¹) (tK (σ • x)) →
      σ • uK (q x) = MulAut.conj ((σ • h) * h⁻¹) (uK (q y)))
    (a : XS) : d.symm (q (c (σ • a))) = σ • d.symm (q (c a)) := by
  have key := hfrob (c a) (c (σ • a)) (by
    rw [hc, ht, hc, hs, MulAut.conj_apply, smul_conj]
    group)
  have h₁ : q (c a) = d (d.symm (q (c a))) := (d.apply_symm_apply _).symm
  have h₂ : q (c (σ • a)) = d (d.symm (q (c (σ • a)))) := (d.apply_symm_apply _).symm
  rw [h₁, h₂, hd, hd, smul_conj, ← hb, MulAut.conj_apply] at key
  have e : ∀ k h' y : XH, (k * h'⁻¹) * (h' * y * h'⁻¹) * (k * h'⁻¹)⁻¹ = k * y * k⁻¹ := by
    intros
    group
  rw [e] at key
  exact hbi (mul_left_cancel (mul_right_cancel key)).symm

/-- The inertia step: if `g`, `h` are fixed by `τ` and `q` commutes with `τ`, then so does
`d⁻¹ ∘ q ∘ c`. -/
theorem inertia_step (sK : XS →* XG) (tK : XT →* XG) (bK : XB →* XH) (uK : XU →* XH)
    (c : XS →* XT) (d : XB ≃* XU) (q : XT →* XU) (g : XG) (h : XH) (τ : Γ)
    (hs : ∀ a, sK (τ • a) = τ • sK a) (ht : ∀ x, tK (τ • x) = τ • tK x)
    (hb : ∀ x, bK (τ • x) = τ • bK x) (hu : ∀ x, uK (τ • x) = τ • uK x)
    (hti : Function.Injective tK) (hui : Function.Injective uK)
    (hc : ∀ a, tK (c a) = g * sK a * g⁻¹) (hd : ∀ x, uK (d x) = h * bK x * h⁻¹)
    (hg : τ • g = g) (hh : τ • h = h) (hq : ∀ x, τ • q x = q (τ • x))
    (a : XS) : d.symm (q (c (τ • a))) = τ • d.symm (q (c a)) := by
  have hca : c (τ • a) = τ • c a := hti (by rw [hc, ht, hc, hs, smul_conj, hg])
  have hdb : ∀ x, d (τ • x) = τ • d x := fun x => hui (by rw [hd, hu, hd, hb, smul_conj, hh])
  rw [hca, ← hq]
  apply d.injective
  rw [hdb, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

end Abstract

section Closure

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Every Galois automorphism is, up to an automorphism fixing a given finite extension, a power
of the diagram Frobenius times an inertia element. -/
theorem exists_frobenius_inertia_mul (L : IntermediateField F (SeparableClosure F))
    [FiniteDimensional F L] (τ : SeparableClosure F ≃ₐ[F] SeparableClosure F) :
    ∃ m : ℤ, ∃ ε ∈ separableInertia F, ∃ ν ∈ L.fixingSubgroup,
      τ = diagramFrobenius F ^ m * ε * ν := by
  have hφ := (exists_fixedField_arithmeticFrobenius F).choose_spec.1
  have : FiniteDimensional F ↥(L ⊓ inertiaFixedField F) :=
    FiniteDimensional.of_injective
      (IntermediateField.inclusion (inf_le_left : L ⊓ inertiaFixedField F ≤ L)).toLinearMap
      (IntermediateField.inclusion (inf_le_left : L ⊓ inertiaFixedField F ≤ L)).injective
  obtain ⟨m, hm⟩ := UnramifiedUnitLangProof.exists_zpow_eq_on _ hφ
    (inf_le_right : L ⊓ inertiaFixedField F ≤ inertiaFixedField F) τ
  set σ := diagramFrobenius F
  let H : Subgroup (SeparableClosure F ≃ₐ[F] SeparableClosure F) :=
    L.fixingSubgroup ⊔ separableInertia F
  have hHo : IsOpen (H : Set (SeparableClosure F ≃ₐ[F] SeparableClosure F)) :=
    Subgroup.isOpen_mono le_sup_left L.fixingSubgroup_isOpen
  have hHc : IsClosed (H : Set (SeparableClosure F ≃ₐ[F] SeparableClosure F)) :=
    Subgroup.isClosed_of_isOpen H hHo
  have hfix : IntermediateField.fixedField H ≤ L ⊓ inertiaFixedField F := by
    refine le_inf ?_ ?_
    · calc IntermediateField.fixedField H ≤ IntermediateField.fixedField L.fixingSubgroup :=
            IntermediateField.fixedField_antitone le_sup_left
        _ = L := InfiniteGalois.fixedField_fixingSubgroup L
    · exact IntermediateField.fixedField_antitone le_sup_right
  have hω : τ⁻¹ * σ ^ m ∈ H := by
    have h1 : τ⁻¹ * σ ^ m ∈ (L ⊓ inertiaFixedField F).fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro e he
      rw [AlgEquiv.mul_apply, show (σ ^ m) e = τ e from hm e he, ← AlgEquiv.mul_apply,
        inv_mul_cancel, AlgEquiv.one_apply]
    have h2 := IntermediateField.fixingSubgroup_antitone hfix h1
    rwa [InfiniteGalois.fixingSubgroup_fixedField ⟨H, hHc⟩] at h2
  have hω' : τ⁻¹ * σ ^ m ∈ (L.fixingSubgroup : Set (SeparableClosure F ≃ₐ[F] SeparableClosure F)) *
      ((separableInertia F : Subgroup (SeparableClosure F ≃ₐ[F] SeparableClosure F)) :
        Set (SeparableClosure F ≃ₐ[F] SeparableClosure F)) := by
    rw [← Subgroup.mul_normal]
    exact hω
  obtain ⟨ν, hν, ε, hε, hνε'⟩ := hω'
  have hνε : ν * ε = τ⁻¹ * σ ^ m := hνε'
  refine ⟨m, ε⁻¹, inv_mem hε, ν⁻¹, inv_mem hν, ?_⟩
  have : τ = σ ^ m * (ν * ε)⁻¹ := by
    rw [hνε, mul_inv_rev, mul_inv_cancel_left, inv_inv]
  rw [this, mul_inv_rev, mul_assoc]

/-- A map between two sets with a Galois action, which commutes with the diagram Frobenius and
with the inertia subgroup, and whose arguments and values have finite fields of definition,
commutes with every Galois automorphism. -/
theorem equivariant_of_frobenius_inertia {X Y : Type*}
    [MulAction (SeparableClosure F ≃ₐ[F] SeparableClosure F) X]
    [MulAction (SeparableClosure F ≃ₐ[F] SeparableClosure F) Y] (p : X → Y)
    (hfix : ∀ a, ∃ L : IntermediateField F (SeparableClosure F), FiniteDimensional F L ∧
      ∀ ν ∈ L.fixingSubgroup, ν • a = a ∧ ν • p a = p a)
    (hσ : ∀ a, p (diagramFrobenius F • a) = diagramFrobenius F • p a)
    (hI : ∀ ε ∈ separableInertia F, ∀ a, p (ε • a) = ε • p a)
    (ρ : SeparableClosure F ≃ₐ[F] SeparableClosure F) (a : X) : p (ρ • a) = ρ • p a := by
  let Z : Subgroup (SeparableClosure F ≃ₐ[F] SeparableClosure F) :=
    { carrier := {ρ | ∀ a, p (ρ • a) = ρ • p a}
      one_mem' := fun a => by simp only [one_smul]
      mul_mem' := fun {ρ₁ ρ₂} h₁ h₂ a => by
        simp only [Set.mem_ofPred_eq] at h₁ h₂ ⊢
        rw [mul_smul, h₁, h₂, mul_smul]
      inv_mem' := fun {ρ₁} h₁ a => by
        simp only [Set.mem_ofPred_eq] at h₁ ⊢
        rw [eq_inv_smul_iff, ← h₁, smul_inv_smul] }
  have hσZ : diagramFrobenius F ∈ Z := hσ
  have hIZ : separableInertia F ≤ Z := fun ε hε => hI ε hε
  obtain ⟨L, hL, hLfix⟩ := hfix a
  obtain ⟨m, ε, hε, ν, hν, rfl⟩ := exists_frobenius_inertia_mul L ρ
  have hZ : diagramFrobenius F ^ m * ε ∈ Z := mul_mem (zpow_mem hσZ m) (hIZ hε)
  rw [mul_smul (diagramFrobenius F ^ m * ε) ν a, (hLfix ν hν).1, hZ a,
    mul_smul (diagramFrobenius F ^ m * ε) ν (p a), (hLfix ν hν).2]

end Closure

section Points

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- `diagramExtensionPoints f` composes the corresponding rational point of `G_K` with `f`. -/
theorem diagramExtensionPoints_apply {G H : GroupScheme (Spec (CommRingCat.of F))}
    (f : baseChanged F K G ⟶ baseChanged F K H) (x : G.affinePoints (CommAlgCat.of F K)) :
    diagramExtensionPoints f x =
      TransferFactor.basePoints F K H ((TransferFactor.basePoints F K G).symm x ≫ f.hom.hom) := by
  rw [basePoints_comp, MulEquiv.apply_symm_apply]

/-- `diagramExtensionPoints` is functorial: composition. -/
theorem diagramExtensionPoints_comp {G H J : GroupScheme (Spec (CommRingCat.of F))}
    (f : baseChanged F K G ⟶ baseChanged F K H) (g : baseChanged F K H ⟶ baseChanged F K J)
    (x : G.affinePoints (CommAlgCat.of F K)) :
    diagramExtensionPoints (f ≫ g) x = diagramExtensionPoints g (diagramExtensionPoints f x) := by
  rw [diagramExtensionPoints_apply (f ≫ g), diagramExtensionPoints_apply f,
    diagramExtensionPoints_apply g, MulEquiv.symm_apply_apply, Grp.comp_hom_hom, Category.assoc]

/-- `diagramExtensionPoints` is functorial: identities. -/
theorem diagramExtensionPoints_id (G : GroupScheme (Spec (CommRingCat.of F)))
    (x : G.affinePoints (CommAlgCat.of F K)) :
    diagramExtensionPoints (𝟙 (baseChanged F K G)) x = x := by
  rw [diagramExtensionPoints_apply, Grp.id_hom_hom, Category.comp_id, MulEquiv.apply_symm_apply]

/-- On `K`-points, the base change of a homomorphism acts as the homomorphism itself. -/
theorem affinePointsTarget_eq_diagramExtensionPoints {G H : GroupScheme (Spec (CommRingCat.of F))}
    (f : G ⟶ H) (x : G.affinePoints (CommAlgCat.of F K)) :
    G.affinePointsTarget f (CommAlgCat.of F K) x =
      diagramExtensionPoints (G := G) (H := H)
        ((GroupScheme.baseChange (algebraBaseMap F K)).map f) x := by
  rw [diagramExtensionPoints_apply]
  refine Eq.trans ?_ (TransferFactor.basePoints_comp_baseChange f _).symm
  rw [MulEquiv.apply_symm_apply]

/-- The inverse of an isomorphism of base-changed tori undoes it on `K`-points. -/
theorem diagramExtensionPoints_inv_hom {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    (c : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj U)
    (x : affinePoints T.toGrp (CommAlgCat.of F K)) :
    diagramExtensionPoints (G := U.toGrp) (H := T.toGrp) (CommGroupScheme.groupHom c.inv)
      (diagramExtensionPoints (G := T.toGrp) (H := U.toGrp) (CommGroupScheme.groupHom c.hom) x) =
        x := by
  rw [← diagramExtensionPoints_comp]
  have e : CommGroupScheme.groupHom c.hom ≫ CommGroupScheme.groupHom c.inv =
      𝟙 (baseChanged F K T.toGrp) :=
    congrArg Additive.toMul c.hom_inv_id
  rw [e, diagramExtensionPoints_id]

/-- An isomorphism of base-changed tori gives an isomorphism of their `K`-points. -/
def pointsEquiv {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    (c : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj U) :
    affinePoints T.toGrp (CommAlgCat.of F K) ≃* affinePoints U.toGrp (CommAlgCat.of F K) where
  toFun := diagramExtensionPoints (G := T.toGrp) (H := U.toGrp) (CommGroupScheme.groupHom c.hom)
  invFun := diagramExtensionPoints (G := U.toGrp) (H := T.toGrp) (CommGroupScheme.groupHom c.inv)
  left_inv x := diagramExtensionPoints_inv_hom c x
  right_inv x := diagramExtensionPoints_inv_hom c.symm x
  map_mul' := map_mul _

/-- `pointsEquiv c` is `diagramExtensionPoints` of `c`. -/
theorem pointsEquiv_apply {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    (c : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj U)
    (x : affinePoints T.toGrp (CommAlgCat.of F K)) :
    pointsEquiv c x =
      diagramExtensionPoints (G := T.toGrp) (H := U.toGrp) (CommGroupScheme.groupHom c.hom) x :=
  rfl

/-- The inverse of `pointsEquiv c` is `diagramExtensionPoints` of `c⁻¹`. -/
theorem pointsEquiv_symm_apply {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    (c : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj U)
    (x : affinePoints U.toGrp (CommAlgCat.of F K)) :
    (pointsEquiv c).symm x =
      diagramExtensionPoints (G := U.toGrp) (H := T.toGrp) (CommGroupScheme.groupHom c.inv) x :=
  rfl

/-- The section over `K` given by the coefficient comparison is the section `sectionOver`. -/
theorem baseChangeCoeffEquiv_symm_eq_sectionOver (M : GroupScheme (Spec (CommRingCat.of F)))
    (g : M.affinePoints (CommAlgCat.of F K)) :
    (baseChangeCoeffEquiv F K M).symm g = GeometricLie.sectionOver K g := by
  apply (baseChangeCoeffEquiv F K M).injective
  rw [MulEquiv.apply_symm_apply]
  apply Over.OverMorphism.ext
  rw [baseChangeCoeffEquiv_left, GeometricLie.sectionOver,
    AffineWeil.sectionsCoeffEquiv_symm_left]
  exact (congrArg (fun p => p.left)
    ((Lie.affineBaseChangeEquiv F K M K).apply_symm_apply g)).symm.trans
    (Lie.affineBaseChangeEquiv_left F K M K _)

/-- The rational point of `G_K` attached to a `K`-point by `basePoints` is `sectionOver`. -/
theorem basePoints_symm_eq_sectionOver (M : GroupScheme (Spec (CommRingCat.of F)))
    (g : M.affinePoints (CommAlgCat.of F K)) :
    (TransferFactor.basePoints F K M).symm g = GeometricLie.sectionOver K g := by
  apply (TransferFactor.basePoints F K M).injective
  rw [MulEquiv.apply_symm_apply, TransferFactor.basePoints_eq_baseChangeCoeffEquiv',
    ← baseChangeCoeffEquiv_symm_eq_sectionOver, MulEquiv.apply_symm_apply]

/-- On `K`-points, an isomorphism of tori induced by conjugation by `g` is conjugation by `g`. -/
theorem conjugatesTori_points {G : GroupScheme (Spec (CommRingCat.of F))}
    {S T : CommGroupScheme (Spec (CommRingCat.of F))} {s : S.toGrp ⟶ G} {t : T.toGrp ⟶ G}
    {g : G.affinePoints (CommAlgCat.of F K)}
    {c : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj S ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T}
    (hc : GeometricLie.ConjugatesTori K s t g c) (a : affinePoints S.toGrp (CommAlgCat.of F K)) :
    affinePointsTarget T.toGrp t (CommAlgCat.of F K) (pointsEquiv c a) =
      g * affinePointsTarget S.toGrp s (CommAlgCat.of F K) a * g⁻¹ := by
  have key : (CommGroupScheme.groupHom c.hom).hom.hom ≫
      ((GroupScheme.baseChange (algebraBaseMap F K)).map t).hom.hom =
      ((GroupScheme.baseChange (algebraBaseMap F K)).map s).hom.hom ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso
          ((TransferFactor.basePoints F K G).symm g)).hom.hom.hom := by
    rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom, basePoints_symm_eq_sectionOver]
    exact congrArg (fun f => f.hom.hom) hc
  have h1 := TransferFactor.basePoints_comp_baseChange_innerIso s g
    ((TransferFactor.basePoints F K S.toGrp).symm a)
  rw [Grp.comp_hom_hom, ← key, ← Category.assoc, TransferFactor.basePoints_comp_baseChange,
    MulEquiv.apply_symm_apply] at h1
  rw [pointsEquiv_apply, diagramExtensionPoints_apply]
  exact h1

/-- Homomorphisms of group schemes commute with the Galois action on `K`-points. -/
theorem affinePointsTarget_smul {G H : GroupScheme (Spec (CommRingCat.of F))} (f : G ⟶ H)
    (ρ : K ≃ₐ[F] K) (x : G.affinePoints (CommAlgCat.of F K)) :
    G.affinePointsTarget f (CommAlgCat.of F K) (ρ • x) =
      ρ • G.affinePointsTarget f (CommAlgCat.of F K) x := by
  change (_ ≫ x) ≫ f.hom.hom = _ ≫ x ≫ f.hom.hom
  rw [Category.assoc]

/-- A closed subgroup is injective on `K`-points. -/
theorem affinePointsTarget_injective {H G : GroupScheme (Spec (CommRingCat.of F))} (f : H ⟶ G)
    (hf : IsClosedSubgroup f) :
    Function.Injective (H.affinePointsTarget f (CommAlgCat.of F K)) := by
  have : IsClosedImmersion f.hom.hom.left := hf
  have : Mono f.hom.hom := Over.mono_of_mono_left _
  exact fun x y h => (cancel_mono f.hom.hom).mp h

/-- Composition of homomorphisms acts on `K`-points by composition. -/
theorem affinePointsTarget_comp {A B C : GroupScheme (Spec (CommRingCat.of F))} (f : A ⟶ B)
    (g : B ⟶ C) (p : A.affinePoints (CommAlgCat.of F K)) :
    A.affinePointsTarget (f ≫ g) (CommAlgCat.of F K) p =
      B.affinePointsTarget g (CommAlgCat.of F K) (A.affinePointsTarget f (CommAlgCat.of F K) p) := by
  simp only [affinePointsTarget_apply, Grp.comp_hom_hom, Category.assoc]

end Points

section Quotient

variable {XS XT XB XU : Type*} [Group XS] [Group XT] [Group XB] [Group XU]

/-- Transport of a quotient description along isomorphisms intertwining the two endomorphisms. -/
theorem isQuotient_transport (cE : XS ≃* XT) (dE : XB ≃* XU) (q : XT →* XU) (αK : XT →* XT)
    (βK : XS →* XS) (hcomm : ∀ y, cE (βK y) = αK (cE y))
    (hq : Function.Surjective q ∧ ∀ x, q x = 1 ↔ ∃ y, x = y * (αK y)⁻¹)
    (p : XS →* XB) (hp : ∀ x, p x = dE.symm (q (cE x))) :
    Function.Surjective p ∧ ∀ x, p x = 1 ↔ ∃ y, x = y * (βK y)⁻¹ := by
  refine ⟨fun z => ?_, fun x => ?_⟩
  · obtain ⟨w, hw⟩ := hq.1 (dE z)
    exact ⟨cE.symm w, by rw [hp, cE.apply_symm_apply, hw, dE.symm_apply_apply]⟩
  · rw [hp, MulEquiv.map_eq_one_iff, hq.2]
    constructor
    · rintro ⟨y', hy'⟩
      refine ⟨cE.symm y', cE.injective ?_⟩
      rw [map_mul, map_inv, hcomm, cE.apply_symm_apply, hy']
    · rintro ⟨y, rfl⟩
      exact ⟨cE y, by rw [map_mul, map_inv, hcomm]⟩

end Quotient

end DiagramQuotientDescentProof

open DiagramQuotientDescentProof in
/-- The Frobenius correction on the reference tori descends the conjugated quotient, with its
kernel, to the two rational diagram tori. -/
theorem diagramQuotientDescent : DiagramQuotientDescentStatement.{u} := by
  intro F _ _ _ _ _ G H S T B U s t b u hs ht hb hu
  dsimp only
  intro g h c d hc hd θ α β hθg hα hβ ξ hq hI hfrob
  have : IsAffine S.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ hs.1
  have : IsAffine B.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ hb.1
  have : Smooth S.toGrp.X.hom := IsTorus.smooth hs.1
  have : Smooth B.toGrp.X.hom := IsTorus.smooth hb.1
  have hπ₀ : ∀ a, diagramExtensionPoints (G := S.toGrp) (H := B.toGrp)
      (CommGroupScheme.groupHom c.hom ≫ ξ ≫ CommGroupScheme.groupHom d.inv) a =
        (pointsEquiv d).symm (diagramExtensionPoints ξ (pointsEquiv c a)) := fun a =>
    (diagramExtensionPoints_comp (G := S.toGrp) (H := T.toGrp) (J := B.toGrp)
      (CommGroupScheme.groupHom c.hom) (ξ ≫ CommGroupScheme.groupHom d.inv) a).trans
      (diagramExtensionPoints_comp (G := T.toGrp) (H := U.toGrp) (J := B.toGrp) ξ
        (CommGroupScheme.groupHom d.inv) _)
  have hσ : ∀ a, diagramExtensionPoints (G := S.toGrp) (H := B.toGrp)
      (CommGroupScheme.groupHom c.hom ≫ ξ ≫ CommGroupScheme.groupHom d.inv)
        (diagramFrobenius F • a) =
      diagramFrobenius F • diagramExtensionPoints (G := S.toGrp) (H := B.toGrp)
        (CommGroupScheme.groupHom c.hom ≫ ξ ≫ CommGroupScheme.groupHom d.inv) a := fun a => by
    rw [hπ₀, hπ₀]
    exact frobenius_step (affinePointsTarget S.toGrp s _) (affinePointsTarget T.toGrp t _)
      (affinePointsTarget B.toGrp b _) (affinePointsTarget U.toGrp u _)
      (pointsEquiv c).toMonoidHom (pointsEquiv d) (diagramExtensionPoints ξ) g h
      (diagramFrobenius F) (affinePointsTarget_smul s _) (affinePointsTarget_smul t _)
      (affinePointsTarget_smul b _) (affinePointsTarget_injective b hb.2.1)
      (conjugatesTori_points hc) (conjugatesTori_points hd) hfrob a
  have hIn : ∀ ε ∈ separableInertia F, ∀ a, diagramExtensionPoints (G := S.toGrp) (H := B.toGrp)
      (CommGroupScheme.groupHom c.hom ≫ ξ ≫ CommGroupScheme.groupHom d.inv) (ε • a) =
      ε • diagramExtensionPoints (G := S.toGrp) (H := B.toGrp)
        (CommGroupScheme.groupHom c.hom ≫ ξ ≫ CommGroupScheme.groupHom d.inv) a := by
    intro ε hε a
    obtain ⟨hgε, hhε, hqε⟩ := hI ⟨ε, hε⟩
    rw [hπ₀, hπ₀]
    exact inertia_step (affinePointsTarget S.toGrp s _) (affinePointsTarget T.toGrp t _)
      (affinePointsTarget B.toGrp b _) (affinePointsTarget U.toGrp u _)
      (pointsEquiv c).toMonoidHom (pointsEquiv d) (diagramExtensionPoints ξ) g h ε
      (affinePointsTarget_smul s _) (affinePointsTarget_smul t _)
      (affinePointsTarget_smul b _) (affinePointsTarget_smul u _)
      (affinePointsTarget_injective t ht.2.1) (affinePointsTarget_injective u hu.2.1)
      (conjugatesTori_points hc) (conjugatesTori_points hd) hgε hhε hqε a
  have hfix : ∀ a : affinePoints S.toGrp (CommAlgCat.of F (SeparableClosure F)),
      ∃ L : IntermediateField F (SeparableClosure F), FiniteDimensional F L ∧
        ∀ ν ∈ L.fixingSubgroup, ν • a = a ∧
          ν • diagramExtensionPoints (G := S.toGrp) (H := B.toGrp)
            (CommGroupScheme.groupHom c.hom ≫ ξ ≫ CommGroupScheme.groupHom d.inv) a =
          diagramExtensionPoints (G := S.toGrp) (H := B.toGrp)
            (CommGroupScheme.groupHom c.hom ≫ ξ ≫ CommGroupScheme.groupHom d.inv) a := by
    intro a
    obtain ⟨E₁, hE₁, h₁⟩ :=
      LeviCoverIndexProof.exists_finite_fixing S.toGrp (J := PUnit.{u + 1}) (fun _ => a)
    obtain ⟨E₂, hE₂, h₂⟩ := LeviCoverIndexProof.exists_finite_fixing B.toGrp
      (J := PUnit.{u + 1}) (fun _ => diagramExtensionPoints (G := S.toGrp) (H := B.toGrp)
        (CommGroupScheme.groupHom c.hom ≫ ξ ≫ CommGroupScheme.groupHom d.inv) a)
    refine ⟨E₁ ⊔ E₂, inferInstance, fun ν hν => ⟨h₁ ν ?_ PUnit.unit, h₂ ν ?_ PUnit.unit⟩⟩
    · exact IntermediateField.fixingSubgroup_antitone le_sup_left hν
    · exact IntermediateField.fixingSubgroup_antitone le_sup_right hν
  obtain ⟨π, hπ⟩ := exists_hom_of_equivariant (K := SeparableClosure F) (G := S.toGrp)
    (H := B.toGrp) (CommGroupScheme.groupHom c.hom ≫ ξ ≫ CommGroupScheme.groupHom d.inv)
    (fun ρ x => equivariant_of_frobenius_inertia _ hfix hσ hIn ρ x)
  refine ⟨π, hπ, ?_⟩
  have hP : ∀ x, affinePointsTarget S.toGrp π (CommAlgCat.of F (SeparableClosure F)) x =
      (pointsEquiv d).symm (diagramExtensionPoints ξ (pointsEquiv c x)) := fun x => by
    rw [affinePointsTarget_eq_diagramExtensionPoints, hπ]
    exact hπ₀ x
  have hcomm : ∀ y, pointsEquiv c
      (affinePointsTarget S.toGrp β.asIso.hom (CommAlgCat.of F (SeparableClosure F)) y) =
      affinePointsTarget T.toGrp α.asIso.hom (CommAlgCat.of F (SeparableClosure F))
        (pointsEquiv c y) := fun y => by
    apply affinePointsTarget_injective t ht.2.1
    rw [conjugatesTori_points hc, ← affinePointsTarget_comp, ← affinePointsTarget_comp, ← hβ,
      ← hα, affinePointsTarget_comp, affinePointsTarget_comp, conjugatesTori_points hc, map_mul,
      map_mul, map_inv, hθg]
  exact isQuotient_transport (pointsEquiv c) (pointsEquiv d) (diagramExtensionPoints ξ) _ _ hcomm
    hq _ hP

end Langlands.Endoscopy.Weighted
