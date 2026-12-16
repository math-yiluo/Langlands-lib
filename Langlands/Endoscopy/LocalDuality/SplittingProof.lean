import Langlands.Endoscopy.LocalDuality.Splitting
import Langlands.Algebra.BrauerComparison.SeparableRestriction
import Langlands.ClassFieldTheory.Local.FiniteTowerCohomology
import Langlands.GroupScheme.Rational.LocalTorusH1FinitenessProof

/-! # Inflation from a finite Galois splitting field of a torus -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open CategoryTheory _root_.AlgebraicGeometry TwistedConjugacy StableOrbit
open GroupScheme GroupScheme.TorusPointsTensorGalois ClassFieldTheory.Local
open scoped CategoryTheory.MonObj MonoidalCategory

universe u

namespace Splitting

section Inflation

open groupCohomology

variable {Γ Δ B : Type u} [Group Γ] [Group Δ] [CommGroup B] [MulDistribMulAction Γ B]
  (p : Γ →* Δ) (A : Rep.{u} (ULift.{u} ℤ) Δ) (f : A → B)
  (hadd : ∀ x y, f (x + y) = f x * f y)
  (hact : ∀ (σ : Γ) x, f (A.ρ (p σ) x) = σ • f x)
  (hinj : Function.Injective f) (hp : Function.Surjective p)
  (hfixed : ∀ b : B, (∀ σ, p σ = 1 → σ • b = b) → ∃ a, f a = b)

/-- Inflation with a simultaneous change from additive to multiplicative coefficients. -/
private def inflate (z : cocycles₁ A) : TwistedConjugacy.Cocycle Γ B :=
  ⟨fun σ => f (z (p σ)), fun σ τ => by
    dsimp only
    have hz : ∀ g h, z (g * h) = A.ρ g (z h) + z g := (mem_cocycles₁_iff _).mp z.property
    rw [map_mul, hz, hadd, hact, mul_comm]⟩

include hadd hact hinj hp in
private theorem coboundary_iff (y x : cocycles₁ A) (a : A) :
    d₀₁ A a = (⇑y - ⇑x) ↔
      ∀ σ : Γ, f (y (p σ)) = (f a)⁻¹ * f (x (p σ)) * σ • f a := by
  rw [funext_iff, hp.forall]
  apply forall_congr'
  intro σ
  rw [d₀₁_hom_apply, Pi.sub_apply, sub_eq_sub_iff_add_eq_add, ← hinj.eq_iff,
    hadd, hadd, hact, mul_assoc, eq_inv_mul_iff_mul_eq, mul_comm (f a), mul_comm (f (x _))]
  exact eq_comm

include hadd hact hinj hp hfixed in
/-- A cochain relating inflated cocycles is fixed on the kernel and therefore descends. -/
private theorem same_class (y x : cocycles₁ A) :
    H1π A y = H1π A x ↔
      (Quotient.mk (cohomologySetoid Γ B) (inflate p A f hadd hact y)) =
        Quotient.mk _ (inflate p A f hadd hact x) := by
  rw [H1π_eq_iff, eq_comm (a := Quotient.mk _ _), Quotient.eq]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨f a, (coboundary_iff p A f hadd hact hinj hp y x a).mp ha⟩
  · rintro ⟨b, hb⟩
    change ∀ σ : Γ, f (y (p σ)) = b⁻¹ * f (x (p σ)) * σ • b at hb
    have h0 : f 0 = 1 := by
      apply mul_left_cancel (a := f 0)
      rw [← hadd, zero_add, mul_one]
    obtain ⟨a, rfl⟩ := hfixed b fun σ hσ => by
      have h := hb σ
      rw [hσ, cocycles₁_map_one, cocycles₁_map_one, h0, mul_one, eq_inv_mul_iff_mul_eq,
        mul_one] at h
      exact h.symm
    exact ⟨a, (coboundary_iff p A f hadd hact hinj hp y x a).mpr hb⟩

include hadd hact hinj hp hfixed in
/-- Recover a cocycle on the quotient from one that is trivial on the kernel. -/
private theorem descend (c : TwistedConjugacy.Cocycle Γ B)
    (hc : ∀ σ, p σ = 1 → c.val σ = 1) :
    ∃ z : cocycles₁ A, inflate p A f hadd hact z = c := by
  have hconst (σ τ : Γ) (h : p σ = p τ) : c.val σ = c.val τ := by
    have ht := hc (τ⁻¹ * σ) (by rw [map_mul, map_inv, h, inv_mul_cancel])
    simpa only [mul_inv_cancel_left, ht, smul_one, mul_one] using c.property τ (τ⁻¹ * σ)
  have hval (σ : Γ) : ∃ a, f a = c.val σ := by
    refine hfixed _ fun τ hτ => ?_
    have h := hconst (τ * σ) σ (by rw [map_mul, hτ, one_mul])
    rwa [c.property, hc τ hτ, one_mul] at h
  let s := Function.surjInv hp
  have hs := Function.surjInv_eq hp
  choose g hg using hval
  let z (δ : Δ) := g (s δ)
  have hz (σ : Γ) : f (z (p σ)) = c.val σ := (hg _).trans (hconst _ _ (hs _))
  have hmem : z ∈ cocycles₁ A := by
    apply (mem_cocycles₁_iff _).mpr
    rw [hp.forall]
    intro σ
    rw [hp.forall]
    intro τ
    apply hinj
    rw [← map_mul, hadd, hact, hz, hz, hz, c.property, mul_comm]
  exact ⟨⟨z, hmem⟩, Subtype.ext (funext hz)⟩

variable [TopologicalSpace Γ] (hlc : IsLocallyConstant p)
  (hres : ∀ c : TwistedConjugacy.Cocycle Γ B, IsLocallyConstant c.val →
    ∃ b : B, ∀ σ, p σ = 1 → c.val σ = b⁻¹ * σ • b)

include hadd hact hinj hp hfixed hres in
private theorem represent (x : LocallyConstantH1 Γ B) :
    ∃ z : cocycles₁ A, Quotient.mk _ (inflate p A f hadd hact z) = x.val := by
  obtain ⟨c, hc, hx⟩ := x.property
  obtain ⟨b, hb⟩ := hres c hc
  let d : TwistedConjugacy.Cocycle Γ B :=
    ⟨fun σ => b * c.val σ * (σ • b)⁻¹, fun σ τ => by
      dsimp only
      rw [c.property, mul_smul, smul_mul', smul_mul', smul_inv']
      simp only [mul_assoc, inv_mul_cancel_left]⟩
  have hd (σ) (hσ : p σ = 1) : d.val σ = 1 := by
    dsimp only [d]
    rw [hb σ hσ, mul_inv_cancel_left, mul_inv_cancel]
  obtain ⟨z, hz⟩ := descend p A f hadd hact hinj hp hfixed d hd
  refine ⟨z, ?_⟩
  rw [hz, ← hx]
  apply Quotient.sound
  refine ⟨b, fun σ => ?_⟩
  dsimp only [d]
  rw [mul_assoc b, inv_mul_cancel_left, inv_mul_cancel_right]

include hadd hact hinj hp hfixed hlc hres in
/-- The comparison is uniquely determined by its value on cocycle representatives. -/
private theorem comparison :
    ∃! e : Multiplicative (groupCohomology.H1 A) ≃* LocallyConstantH1 Γ B,
      ∀ z : cocycles₁ A, ∃ (c : TwistedConjugacy.Cocycle Γ B) (hc : IsLocallyConstant c.val),
        (∀ σ, c.val σ = f (z (p σ))) ∧
        e (Multiplicative.ofAdd (H1π A z)) = lcClass c hc := by
  let q (z : cocycles₁ A) := Multiplicative.ofAdd (H1π A z)
  have hq : Function.Surjective q := by
    intro x
    obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective x
    induction x using H1_induction_on with
    | h z => exact ⟨z, rfl⟩
  have hc (z : cocycles₁ A) : IsLocallyConstant (inflate p A f hadd hact z).val :=
    hlc.comp (fun δ => f (z δ))
  let g (z : cocycles₁ A) := lcClass (inflate p A f hadd hact z) (hc z)
  have he (y x : cocycles₁ A) : q y = q x ↔ g y = g x := by
    rw [Subtype.ext_iff]
    exact Multiplicative.ofAdd.injective.eq_iff.trans (same_class p A f hadd hact hinj hp hfixed y x)
  let u := g ∘ Function.surjInv hq
  have hu (z : cocycles₁ A) : u (q z) = g z :=
    (he _ _).mp (Function.surjInv_eq hq (q z))
  have hbij : Function.Bijective u := by
    constructor
    · intro a b
      obtain ⟨x, rfl⟩ := hq a
      obtain ⟨y, rfl⟩ := hq b
      rw [hu, hu, he]
      exact id
    · intro x
      obtain ⟨z, hz⟩ := represent p A f hadd hact hinj hp hfixed hres x
      exact ⟨q z, (hu z).trans (Subtype.ext hz)⟩
  have hmul (a b) : u (a * b) = u a * u b := by
    obtain ⟨x, rfl⟩ := hq a
    obtain ⟨y, rfl⟩ := hq b
    have hxy : q (x + y) = q x * q y := congrArg Multiplicative.ofAdd (map_add (H1π A).hom x y)
    rw [← hxy, hu, hu, hu]
    apply Subtype.ext
    change Quotient.mk (cohomologySetoid Γ B) (inflate p A f hadd hact (x + y)) =
      Quotient.mk _ (mulCocycle (inflate p A f hadd hact x) (inflate p A f hadd hact y))
    exact congrArg (Quotient.mk _) (Subtype.ext (funext fun σ => hadd (x (p σ)) (y (p σ))))
  refine ⟨⟨Equiv.ofBijective u hbij, hmul⟩, fun z => ⟨_, hc z, fun _ => rfl, hu z⟩, ?_⟩
  intro e he'
  apply MulEquiv.ext
  intro a
  obtain ⟨z, rfl⟩ := hq a
  obtain ⟨c, hc', heq, hez⟩ := he' z
  change e (q z) = u (q z)
  rw [hu]
  exact hez.trans (Subtype.ext (congrArg (Quotient.mk _) (Subtype.ext (funext heq))))

end Inflation

open GaloisPoint

variable (F E K : Type u) [Field F] [Field E] [Field K]
  [Algebra F E] [Algebra F K] [Algebra E K] [IsScalarTower F E K]
  [IsGalois F E] [IsGalois E K]

/-- Restriction to the kernel is a coboundary by split Hilbert 90 over the middle field. -/
private theorem restriction (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    (hG : IsSplitTorus (GaloisPointComparison.baseChanged F E G))
    (c : TwistedConjugacy.Cocycle Gal(K/F) (G.affinePoints (CommAlgCat.of F K)))
    (hc : IsLocallyConstant c.val) :
    ∃ b : G.affinePoints (CommAlgCat.of F K),
      ∀ σ : Gal(K/F), σ.restrictNormal E = 1 → c.val σ = b⁻¹ * σ • b := by
  let S := GaloisPointComparison.baseChanged F E G
  have : IsAffine S.X.left := by
    change IsAffine (Limits.pullback G.X.hom (GaloisPointComparison.baseMap F E))
    infer_instance
  let e := GaloisPointComparison.coefficientBaseChangeEquiv F E K G
  have he (σ : Gal(K/E)) (x : S.affinePoints (CommAlgCat.of E K)) :
      e (conjugate E K S σ x) = (σ.restrictScalars F) • e x :=
    GaloisPointComparison.coefficientBaseChangeEquiv_conjugate F E K G σ x
  let d (σ : Gal(K/E)) := e.symm (c.val (σ.restrictScalars F))
  have hd (σ τ : Gal(K/E)) : d (σ * τ) = d σ * conjugate E K S σ (d τ) := by
    apply e.injective
    rw [map_mul, he]
    simp only [d, MulEquiv.apply_symm_apply]
    exact c.property (σ.restrictScalars F) (τ.restrictScalars F)
  have hlc : IsLocallyConstant d :=
    (hc.comp_continuous (BrauerComparison.krullRestrictScalars F E K).continuous).comp e.symm
  have h1 : d 1 = 1 := by
    apply mul_left_cancel (a := d 1)
    simpa only [one_mul, conjugate_one, mul_one] using (hd 1 1).symm
  obtain ⟨L, hL, hsub⟩ := (krullTopology_mem_nhds_one_iff E K _).mp
    ((hlc.isOpen_fiber 1).mem_nhds h1)
  obtain ⟨a, ha⟩ := GroupScheme.TorusH1.split_coboundary_of_finite S hG d hd
    ⟨L, hL, fun _ hσ => hsub hσ⟩
  refine ⟨e a, fun σ hσ => ?_⟩
  let τ := towerRestrictionKernelEquiv F E K ⟨σ, hσ⟩
  have h := congrArg e (ha τ)
  rw [map_mul, map_inv, he, show d τ = e.symm (c.val σ) from rfl, MulEquiv.apply_symm_apply] at h
  exact h

end Splitting

open GaloisPoint

/-- Tensor evaluation followed by inflation gives the unique comparison on first cohomology. -/
theorem torusSplitting : TorusSplittingStatement.{u} := by
  intro F E K _ _ _ _ _ _ _ _ _ _ T hT hs
  have : IsGalois F K := IsSepClosure.isGalois
  have : IsGalois E K := IsGalois.tower_top_of_isGalois F E K
  have : IsAffine T.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus T.toGrp hT
  let A := unitsRepresentation F E ⊗ latticeRepresentation F E T
  let i := relativeExtend F E K T.toGrp
  let f (a : A) := i (coefficientEvaluation F E T a).toMul
  refine Splitting.comparison (AlgEquiv.restrictNormalHom E : Gal(K/F) →* Gal(E/F))
    A f ?_ ?_ ?_ (AlgEquiv.restrictNormalHom_surjective K) ?_ ?_ ?_
  · intro x y
    exact (congrArg (fun a : Additive (affinePoints T.toGrp (CommAlgCat.of F E)) => i a.toMul)
      (map_add (coefficientEvaluation F E T) x y)).trans (map_mul i _ _)
  · intro σ x
    have h : (coefficientEvaluation F E T (A.ρ (σ.restrictNormal E) x)).toMul =
        conjugate F E T.toGrp (σ.restrictNormal E) (coefficientEvaluation F E T x).toMul :=
      congrArg (fun a : Additive (affinePoints T.toGrp (CommAlgCat.of F E)) => a.toMul)
        (Rep.hom_comm_apply (tensorPointIso F E T hs).hom (σ.restrictNormal E) x)
    exact (congrArg i h).trans (relativeExtend_conjugate F E K T.toGrp σ _)
  · intro x y h
    exact (coefficientPointEquiv F E T hs).injective
      (Additive.toMul.injective (relativeExtend_injective F E K T.toGrp h))
  · intro b hb
    let x : relativeFixedSubgroup F E K T.toGrp :=
      ⟨b, fun τ => hb (τ.restrictScalars F) (restrictNormal_relativeAut F E K τ)⟩
    obtain ⟨a, ha⟩ := (coefficientPointEquiv F E T hs).surjective
      (Additive.ofMul (relativeAlgebraicDescend F E K T.toGrp x))
    refine ⟨a, ?_⟩
    rw [coefficientPointEquiv_apply] at ha
    unfold f
    rw [ha, toMul_ofMul]
    exact relativeExtend_relativeAlgebraicDescend F E K T.toGrp x
  · exact (IsLocallyConstant.of_discrete (id : Gal(E/F) → Gal(E/F))).comp_continuous
      (BrauerComparison.normalKrullRestriction F E K).continuous
  · exact Splitting.restriction F E K T.toGrp hs

end Langlands.Endoscopy.LocalDuality
