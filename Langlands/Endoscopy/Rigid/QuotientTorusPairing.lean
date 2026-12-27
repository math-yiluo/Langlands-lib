import Langlands.Endoscopy.Rigid.SL2ConjugationReduction
import Langlands.Endoscopy.Rigid.TorusUniquenessAlgebra
import Langlands.Endoscopy.Rigid.TorusRigidCocycle
import Langlands.Endoscopy.Rigid.LiftLevel

/-! # Comparing two torus pairings through a common target object

Two classes `c₁ ∈ H¹(u → W, Z₁ → S₁)` and `c₂ ∈ H¹(u → W, Z₂ → S₂)` mapped into a common object
`[Z' → S']` of Kaletha's category `𝒯` can be compared there: if the dual elements on `S₁` and
`S₂` are pulled back from one dual element on `S'`, the quotient of the two pairings is the pairing
of the quotient of the image classes. When that quotient is inflated from a Galois cocycle, it
can then be evaluated by the Tate–Nakayama pairing (Kaletha 2016, proof of Proposition 5.6). -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K] [IsGalois F K]
  {W : UExtension F K}

section Lattice

omit [IsSepClosure F K] [IsGalois F K] in
/-- A morphism of `𝒯` carries `I Y ⊆ Ȳ` into `I Y' ⊆ Ȳ'`. -/
theorem latticeMap_mem_augmentationImage_of_comm {X X' : TorusObject F} (f : X.S ⟶ X'.S)
    (fbar : X.Sbar ⟶ X'.Sbar) (hq : X.q ≫ fbar = f ≫ X'.q) {v : Ylat F K X.Sbar}
    (hv : v ∈ augmentationImage (K := K) X.q) :
    latticeMap fbar v ∈ augmentationImage (K := K) X'.q := by
  have h1 : ∀ m : Ylat F K X.S,
      latticeMap (K := K) fbar (latticeMap X.q m) = latticeMap X'.q (latticeMap f m) :=
    fun m => by rw [← latticeMap_comp, hq, latticeMap_comp]
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨σ, y, rfl⟩ := hx
    apply Submodule.subset_span
    refine ⟨σ, latticeMap f y, ?_⟩
    rw [map_sub, torusAction_latticeMap X.q σ y, h1, h1, torusAction_latticeMap X'.q σ,
      torusAction_latticeMap f σ y]
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_zsmul]; exact Submodule.smul_mem _ a hx

omit [IsSepClosure F K] [IsGalois F K] in
/-- A morphism of `𝒯` carries `Ȳ_{+,tor}` into `Ȳ'_{+,tor}`. -/
theorem ybarPlus_mk_latticeMap_mem_torsion_of_comm {X X' : TorusObject F} (f : X.S ⟶ X'.S)
    (fbar : X.Sbar ⟶ X'.Sbar) (hq : X.q ≫ fbar = f ≫ X'.q) {ybar : Ylat F K X.Sbar}
    (h : YbarPlus.mk (K := K) X.q ybar ∈ Submodule.torsion ℤ (YbarPlus (K := K) X.q)) :
    YbarPlus.mk (K := K) X'.q (latticeMap fbar ybar) ∈
      Submodule.torsion ℤ (YbarPlus (K := K) X'.q) := by
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).mp h
  refine (Submodule.mem_torsion_iff _).mpr ⟨a, ?_⟩
  change (a : ℤ) • YbarPlus.mk _ ybar = 0 at ha
  change (a : ℤ) • YbarPlus.mk _ (latticeMap fbar ybar) = 0
  unfold YbarPlus.mk at ha ⊢
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at ha ⊢
  rw [← map_zsmul]
  exact latticeMap_mem_augmentationImage_of_comm f fbar hq ha

end Lattice

section Pairing

/-- **Naturality of the torus pairing.** For a morphism `(f, f̄, g)` of `𝒯` and dual elements
`ṡ`, `ṡ'` with `ṡ = ṡ' ∘ f̄_*` on `Ȳ_+`, the pairing of `x` with `ṡ` equals the pairing of its image
with `ṡ'`. -/
theorem torusPairing_schemeMap {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    {iotaT : TorusFamily W} (hiota : IsKalethaTorusFamily inv W iotaT)
    {X X' : TorusObject F} (hX : X.IsValid K) (hX' : X'.IsValid K)
    (f : X.S ⟶ X'.S) (fbar : X.Sbar ⟶ X'.Sbar) (g : X.Z ⟶ X'.Z)
    (hz : X.z ≫ CommGroupScheme.groupHom f = g ≫ X'.z) (hq : X.q ≫ fbar = f ≫ X'.q)
    (s : TorusDualPlus (K := K) X) (s' : TorusDualPlus (K := K) X')
    (hs : ∀ ybar : Ylat F K X.Sbar, s (Multiplicative.ofAdd (YbarPlus.mk X.q ybar)) =
      s' (Multiplicative.ofAdd (YbarPlus.mk X'.q (latticeMap fbar ybar))))
    (x : SchemeRigidH1 W X.z) :
    torusPairing iotaT X' hX' (schemeMap W X.z X'.z (CommGroupScheme.groupHom f) g hz x) s' =
      torusPairing iotaT X hX x s := by
  obtain ⟨ybar, hybar⟩ := Submodule.Quotient.mk_surjective _ ((iotaT X hX).symm x).val
  have hy : YbarPlus.mk X.q ybar = ((iotaT X hX).symm x).val := hybar
  let y' : YbarPlusTor (K := K) X'.q :=
    ⟨YbarPlus.mk X'.q (latticeMap fbar ybar),
      ybarPlus_mk_latticeMap_mem_torsion_of_comm f fbar hq (by rw [hy]; exact Subtype.prop _)⟩
  have e := hiota.natural X X' hX hX' f fbar g hz hq ((iotaT X hX).symm x) y' ybar hy rfl
  rw [Equiv.apply_symm_apply] at e
  rw [torusPairing, torusPairing, ← e, Equiv.symm_apply_apply, ← hy]
  exact (hs ybar).symm

/-- The pairing of an inverse class is the inverse of the pairing. -/
theorem torusPairing_inv_class {iotaT : TorusFamily W}
    (hadd : ∀ (X : TorusObject F) (hX : X.IsValid K) (a b : YbarPlusTor (K := K) X.q),
      iotaT X hX (a + b) = iotaT X hX a * iotaT X hX b)
    (X : TorusObject F) (hX : X.IsValid K) (c : SchemeRigidH1 W X.z)
    (s : TorusDualPlus (K := K) X) :
    torusPairing iotaT X hX c⁻¹ s = (torusPairing iotaT X hX c s)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← torusPairing_mul hadd, inv_mul_cancel, torusPairing_one hadd]

/-- **Two pairings through a common target.** Let `(fᵢ, f̄ᵢ, gᵢ) : Xᵢ → X'` be morphisms of `𝒯`
and let `ṡᵢ = ṡ' ∘ (f̄ᵢ)_*`. If the images of `c₁` and `c₂` in `H¹(u → W, Z' → S')` differ by
`x`, then `⟨c₂, ṡ₂⟩ = ⟨c₁, ṡ₁⟩ ⟨x, ṡ'⟩`. -/
theorem torusPairing_eq_mul_of_schemeMap_eq
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    {iotaT : TorusFamily W} (hiota : IsKalethaTorusFamily inv W iotaT)
    {X₁ X₂ X' : TorusObject F} (hX₁ : X₁.IsValid K) (hX₂ : X₂.IsValid K) (hX' : X'.IsValid K)
    (f₁ : X₁.S ⟶ X'.S) (fbar₁ : X₁.Sbar ⟶ X'.Sbar) (g₁ : X₁.Z ⟶ X'.Z)
    (hz₁ : X₁.z ≫ CommGroupScheme.groupHom f₁ = g₁ ≫ X'.z) (hq₁ : X₁.q ≫ fbar₁ = f₁ ≫ X'.q)
    (f₂ : X₂.S ⟶ X'.S) (fbar₂ : X₂.Sbar ⟶ X'.Sbar) (g₂ : X₂.Z ⟶ X'.Z)
    (hz₂ : X₂.z ≫ CommGroupScheme.groupHom f₂ = g₂ ≫ X'.z) (hq₂ : X₂.q ≫ fbar₂ = f₂ ≫ X'.q)
    (s₁ : TorusDualPlus (K := K) X₁) (s₂ : TorusDualPlus (K := K) X₂)
    (s' : TorusDualPlus (K := K) X')
    (hs₁ : ∀ ybar : Ylat F K X₁.Sbar, s₁ (Multiplicative.ofAdd (YbarPlus.mk X₁.q ybar)) =
      s' (Multiplicative.ofAdd (YbarPlus.mk X'.q (latticeMap fbar₁ ybar))))
    (hs₂ : ∀ ybar : Ylat F K X₂.Sbar, s₂ (Multiplicative.ofAdd (YbarPlus.mk X₂.q ybar)) =
      s' (Multiplicative.ofAdd (YbarPlus.mk X'.q (latticeMap fbar₂ ybar))))
    (c₁ : SchemeRigidH1 W X₁.z) (c₂ : SchemeRigidH1 W X₂.z) (x : SchemeRigidH1 W X'.z)
    (hx : schemeMap W X₂.z X'.z (CommGroupScheme.groupHom f₂) g₂ hz₂ c₂ =
      schemeMap W X₁.z X'.z (CommGroupScheme.groupHom f₁) g₁ hz₁ c₁ * x) :
    torusPairing iotaT X₂ hX₂ c₂ s₂ =
      torusPairing iotaT X₁ hX₁ c₁ s₁ * torusPairing iotaT X' hX' x s' := by
  rw [← torusPairing_schemeMap hiota hX₂ hX' f₂ fbar₂ g₂ hz₂ hq₂ s₂ s' hs₂,
    ← torusPairing_schemeMap hiota hX₁ hX' f₁ fbar₁ g₁ hz₁ hq₁ s₁ s' hs₁, hx,
    torusPairing_mul hiota.additive]

end Pairing

section Cocycle

omit [IsSepClosure F K] in
/-- If the images in `S'(K)` of rigid cocycles `C₁`, `C₂` satisfy
`f₂(C₂(w)) = t⁻¹ · f₁(C₁(w)) · e(σ_w) · σ_w(t)` for a locally constant Galois cocycle `e` of `S'`
and `t ∈ S'(K)`, then the image of `[C₂]` is the image of `[C₁]` times the inflation of `[e]`. -/
theorem schemeMap_mk_eq_mul_schemeInflation {X₁ X₂ X' : TorusObject F}
    (f₁ : X₁.S ⟶ X'.S) (g₁ : X₁.Z ⟶ X'.Z) (hz₁ : X₁.z ≫ CommGroupScheme.groupHom f₁ = g₁ ≫ X'.z)
    (f₂ : X₂.S ⟶ X'.S) (g₂ : X₂.Z ⟶ X'.Z) (hz₂ : X₂.z ≫ CommGroupScheme.groupHom f₂ = g₂ ≫ X'.z)
    (C₁ : RigidCocycle W (affinePoints X₁.S.toGrp (CommAlgCat.of F K)) (pointSubgroup K X₁.z))
    (C₂ : RigidCocycle W (affinePoints X₂.S.toGrp (CommAlgCat.of F K)) (pointSubgroup K X₂.z))
    (e : Cocycle (K ≃ₐ[F] K) (affinePoints X'.S.toGrp (CommAlgCat.of F K)))
    (he : IsLocallyConstant e.val) (t : affinePoints X'.S.toGrp (CommAlgCat.of F K))
    (h : ∀ w : W.carrier,
      affinePointsTarget X₂.S.toGrp (CommGroupScheme.groupHom f₂) (CommAlgCat.of F K)
          (C₂.val.val w) =
        t⁻¹ * (affinePointsTarget X₁.S.toGrp (CommGroupScheme.groupHom f₁) (CommAlgCat.of F K)
          (C₁.val.val w) * e.val (W.proj w)) * W.proj w • t) :
    schemeMap W X₂.z X'.z (CommGroupScheme.groupHom f₂) g₂ hz₂ (RigidH1.mk W C₂) =
      schemeMap W X₁.z X'.z (CommGroupScheme.groupHom f₁) g₁ hz₁ (RigidH1.mk W C₁) *
        schemeInflation W X'.z ⟨Quotient.mk _ e, e, he, rfl⟩ := by
  rw [schemeInflation, inflation_eq_mk _ e he rfl]
  refine Eq.symm (Quotient.sound ?_)
  refine ⟨t, fun w => ?_⟩
  rw [W.smul_def]
  exact h w

end Cocycle

end Langlands.Endoscopy.Rigid
