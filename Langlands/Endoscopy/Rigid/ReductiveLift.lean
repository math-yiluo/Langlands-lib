import Langlands.Endoscopy.Rigid.ReductivePullback
import Langlands.Endoscopy.Rigid.QuotientMapFibre
import Langlands.Endoscopy.Rigid.LevelProjSepClosedProof
import Langlands.Endoscopy.LocalDuality.RegularKernelProof
import Langlands.Endoscopy.LocalDuality.ZExtensionLiftProof

/-! # Lifting a rigid class to the pullback of a z-extension -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace Langlands.Endoscopy.Rigid.ReductiveObject

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open TwistedConjugacy ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open scoped _root_.CategoryTheory.MonObj

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {X : ReductiveObject F} {W : UExtension F K}

local notation "𝔸" => CommAlgCat.of F K
local notation "Γ" => K ≃ₐ[F] K

/-- Lift a locally constant cocycle itself by conjugating a lift of its class. -/
theorem liftCocycle [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (a : Cocycle Γ (G.affinePoints 𝔸))
    (ha : IsLocallyConstant a.val) :
    ∃ (t : ZExtension G) (b : Cocycle Γ (t.H.affinePoints 𝔸)),
      IsLocallyConstant b.val ∧ ∀ σ, a.val σ = b.val σ ≫ t.p.hom.hom := by
  let x : SchemeH1 F K G := ⟨Quotient.mk _ a, a, ha, rfl⟩
  obtain ⟨t, ⟨y, hy⟩, -⟩ := zExtensionLift regularZExtension F K G hG x x
  obtain ⟨c, hc, hcy⟩ := y.property
  let p := t.H.affinePointsTarget t.p 𝔸
  have hp : ∀ (σ : Γ) g, p (σ • g) = σ • p g := affinePointsTarget_smul t.p
  have he : (Quotient.mk _ (mapCocycle p hp c) : H1 Γ (G.affinePoints 𝔸)) = Quotient.mk _ a :=
    (congrArg (mapH1 p hp) hcy).trans (congrArg Subtype.val hy)
  obtain ⟨k, hk⟩ := Quotient.exact he
  have := IsAlgClosure.isAlgClosed (R := F) (K := K)
  have hr := t.isZExtension.source_reductive
  have := hr.isAffineHom
  have := hr.smooth
  obtain ⟨g, hg⟩ := quotient_points hr hG t.isZExtension.quotient k
  let b : Cocycle Γ (t.H.affinePoints 𝔸) :=
    ⟨fun σ => g⁻¹ * c.val σ * σ • g, fun σ τ => by
      dsimp only
      rw [c.property, mul_smul, smul_mul', smul_mul', smul_inv']
      group⟩
  refine ⟨t, b, (hc.comp (fun v => g⁻¹ * v)).mul (QuotientMap.smul_isLocallyConstant t.H g),
    fun σ => ?_⟩
  change a.val σ = p (g⁻¹ * c.val σ * σ • g)
  change p g = k at hg
  rw [map_mul, map_mul, map_inv, hp, hg]
  exact hk σ

/-- On a finite level the restriction of a rigid cocycle factors through the given inclusion. -/
theorem restriction_level [CharZero F] (hX : X.IsValid K)
    (c : RigidCocycle W (X.G.affinePoints 𝔸) (pointSubgroup K X.z)) :
    ∃ (i : Level F K) (f : LevelU i →* X.Z.affinePoints 𝔸),
      ∀ x, c.val.val (W.incl x) = f (levelProj i x) ≫ X.z.hom.hom := by
  obtain ⟨-, φ, ⟨i, ψ, hψ⟩, hZφ, hφ⟩ := c.property
  have hm : ∀ y, ψ y ∈ pointSubgroup K X.z := by
    intro y
    obtain ⟨x, rfl⟩ := levelProjSurjectiveViaSepClosed F K i y
    have := hZφ x
    rw [hψ] at this
    exact this
  have := hX.mono
  have hinj := QuotientMap.affinePointsTarget_injective (K := K) X.z
  let f := (MonoidHom.ofInjective hinj).symm.toMonoidHom.comp (ψ.codRestrict _ hm)
  refine ⟨i, f, fun x => ?_⟩
  rw [hφ, hψ]
  exact (MonoidHom.apply_ofInjective_symm hinj (ψ.codRestrict _ hm (levelProj i x))).symm

/-- Pair the given cocycle with a Galois cocycle lifting its projection. -/
theorem pair_rigid [CharZero F] (hX : X.IsValid K)
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range X.z) X.q)
    (t : ZExtension X.Gbar)
    (c : RigidCocycle W (X.G.affinePoints 𝔸) (pointSubgroup K X.z))
    (b : Cocycle Γ (t.H.affinePoints 𝔸)) (hb : IsLocallyConstant b.val)
    (he : ∀ w, c.val.val w ≫ X.q.hom.hom = b.val (W.proj w) ≫ t.p.hom.hom) :
    ∃ y : SchemeRigidH1 W (pullZ hq t),
      schemeMap W (pullZ hq t) X.z (subgroupIntersectionFst X.q t.p) (𝟙 X.Z)
        (by rw [pullZ_fst, Category.id_comp]) y = Quotient.mk _ c := by
  let P := subgroupIntersection_isPullback X.q t.p
  let d : W.carrier → (subgroupIntersection X.q t.p).affinePoints 𝔸 :=
    fun w => P.lift _ _ (he w)
  have hr (w : W.carrier) : d w ≫ (subgroupIntersectionFst X.q t.p).hom.hom = c.val.val w :=
    P.lift_fst _ _ (he w)
  have hs (w : W.carrier) : d w ≫ (subgroupIntersectionSnd X.q t.p).hom.hom = b.val (W.proj w) :=
    P.lift_snd _ _ (he w)
  have hmul (v w : W.carrier) : d (v * w) = d v * v • d w := by
    apply P.hom_ext
    · rw [hr, MonObj.mul_comp, hr, c.val.property]
      change _ = _ * ((GaloisCocycle.arrow F K (W.proj v) ≫ d w) ≫ _)
      rw [Category.assoc, hr]
      rfl
    · rw [hs, MonObj.mul_comp, hs, map_mul, b.property]
      change _ = _ * ((GaloisCocycle.arrow F K (W.proj v) ≫ d w) ≫ _)
      rw [Category.assoc, hs]
      rfl
  have hd : IsLocallyConstant d := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun v => ?_
    filter_upwards [c.property.1.eventually_eq v,
      (hb.comp_continuous W.continuous_proj).eventually_eq v] with w hw hw'
    apply P.hom_ext
    · rw [hr, hr, hw]
    · rw [hs, hs]; exact hw'
  obtain ⟨i, f, hf⟩ := restriction_level hX c
  let ψ := (X.Z.affinePointsTarget (pullZ hq t) 𝔸).comp f
  have hrig : IsRigidCocycle W _ (pointSubgroup K (pullZ hq t)) ⟨d, hmul⟩ := by
    refine ⟨hd, ψ.comp (levelProj i), ⟨i, ψ, rfl⟩, fun x => ⟨f (levelProj i x), rfl⟩,
      fun x => ?_⟩
    change d (W.incl x) = f (levelProj i x) ≫ (pullZ hq t).hom.hom
    apply P.hom_ext
    · rw [hr, Category.assoc, ← Grp.comp_hom_hom, pullZ_fst, hf]
    · rw [hs, Category.assoc, ← Grp.comp_hom_hom, pullZ_snd, W.proj_incl, cocycle_one]
      change 1 = _ ≫ (1 : X.Z.X ⟶ t.H.X)
      rw [MonObj.comp_one]
  refine ⟨Quotient.mk _ ⟨⟨d, hmul⟩, hrig⟩, ?_⟩
  apply congrArg (Quotient.mk _)
  exact Subtype.ext (Subtype.ext (funext hr))

/-- Each rigid class comes from the pullback of some z-extension of the quotient. -/
theorem lift_pull [CharZero F] (hX : X.IsValid K)
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range X.z) X.q)
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers} (hW : W.IsCanonical inv)
    (x : SchemeRigidH1 W X.z) :
    ∃ (t : ZExtension X.Gbar) (y : SchemeRigidH1 W (pullZ hq t)),
      schemeMap W (pullZ hq t) X.z (subgroupIntersectionFst X.q t.p) (𝟙 X.Z)
        (by rw [pullZ_fst, Category.id_comp]) y = x := by
  induction x using Quotient.inductionOn with
  | h c =>
  obtain ⟨s, _, hs, hps, -, -⟩ := id hW
  let q := X.G.affinePointsTarget X.q 𝔸
  have hqZ : ∀ m ∈ pointSubgroup K X.z, q m = 1 := fun m hm => (hX.ker m).mpr hm
  let a := quotientCocycle W q hqZ (affinePointsTarget_smul X.q) c
  have ha (w : W.carrier) : a.val (W.proj w) = q (c.val.val w) :=
    quotient_cocycle_congr W q hqZ c (Function.surjInv_eq W.surjective_proj (W.proj w))
  have hlc : IsLocallyConstant a.val := by
    have he : a.val = fun σ => q (c.val.val (s σ)) := funext fun σ => by
      simpa only [hps] using ha (s σ)
    rw [he]
    exact (c.property.1.comp_continuous hs).comp q
  obtain ⟨t, b, hb, he⟩ := liftCocycle hX.reductive_bar a hlc
  refine ⟨t, pair_rigid hX hq t c b hb fun w => ?_⟩
  change q (c.val.val w) = _
  rw [← ha]
  exact he (W.proj w)

end Langlands.Endoscopy.Rigid.ReductiveObject
