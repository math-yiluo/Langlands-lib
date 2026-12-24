import Langlands.Endoscopy.Cover.AdmissibleCharacter
import Langlands.Endoscopy.Cover.LiftSection
import Langlands.GroupScheme.Torus.SplittingAssembly

/-! # Descent of the signed orbit product -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

universe u v

namespace CoverDatum

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} [Finite R]
  {D : CoverDatum F K T R} {χ χ' ζ : R → Kˣ → ℂˣ}

theorem IsCharacterFamily.one (h : D.IsCharacterFamily χ) (a : R) : χ a 1 = 1 := by
  have e := h.map_mul a 1 (D.fieldUnits a).one_mem 1 (D.fieldUnits a).one_mem
  rw [one_mul] at e
  exact mul_left_cancel (show χ a 1 * χ a 1 = χ a 1 * 1 by rw [← e, mul_one])

theorem IsChi.div (h' : D.IsChi χ') (h : D.IsChi χ) : D.IsZeta (χ' / χ) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro a x hx y hy
    simp only [Pi.div_apply, h'.map_mul a x hx y hy, h.map_mul a x hx y hy]
    exact mul_div_mul_comm _ _ _ _
  · intro s a x hx
    simp only [Pi.div_apply, h'.galois s a x hx, h.galois s a x hx]
  · intro a x hx
    simp only [Pi.div_apply, h'.neg a x hx, h.neg a x hx, inv_div, inv_div_inv]
  · intro a ha x hx
    exact div_eq_one.mpr ((h'.quadratic a ha x hx).trans (h.quadratic a ha x hx).symm)

theorem IsChi.mul_zeta (h : D.IsChi χ) (g : D.IsZeta ζ) : D.IsChi (χ * ζ) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro a x hx y hy
    simp only [Pi.mul_apply, h.map_mul a x hx y hy, g.map_mul a x hx y hy]
    exact mul_mul_mul_comm _ _ _ _
  · intro s a x hx
    simp only [Pi.mul_apply, h.galois s a x hx, g.galois s a x hx]
  · intro a x hx
    simp only [Pi.mul_apply, h.neg a x hx, g.neg a x hx, mul_inv]
  · intro a ha x hx
    simp only [Pi.mul_apply, h.quadratic a ha x hx, g.trivial a ha x hx, mul_one]

/-- A coordinate above the identity is fixed by the whole pair stabilizer at a
symmetric index, and equals one at an asymmetric index. -/
theorem vertical_coordinate {a : R} {z : Kˣ} (hz : z ∈ D.fieldUnits a)
    (ho : D.orbitMap a z = 1) :
    (D.Symmetric a → z ∈ D.pairUnits a) ∧ (¬ D.Symmetric a → z = 1) := by
  constructor
  · intro ha s hs
    rcases hs with hs | hs
    · exact hz s hs
    rw [orbitMap, dite_eq_left ha] at ho
    have ht : ha.choose (z : K) = z :=
      congrArg Units.val (div_eq_one.mp ho).symm
    have hf : D.act (ha.choose⁻¹ * s) a = a := by
      have he : D.act s a = D.act ha.choose a := hs.trans ha.choose_spec.symm
      rw [map_mul, Equiv.Perm.mul_apply, he, map_inv]
      exact Equiv.symm_apply_apply _ _
    have he := congrArg ha.choose (hz _ hf)
    exact (ha.choose.apply_symm_apply (s (z : K))).symm.trans (he.trans ht)
  · intro ha
    simpa only [orbitMap, dite_eq_right ha, MonoidHom.id_apply] using ho

theorem vertical_lift_coordinate {x : D.lifts} (hx : D.forgetLift x = 1) (O : D.Orbit) :
    (D.Symmetric O.out → x.val.2 O ∈ D.pairUnits O.out) ∧
    (¬ D.Symmetric O.out → x.val.2 O = 1) := by
  apply vertical_coordinate (x.property O).1
  rw [(x.property O).2]
  change D.value O.out (D.forgetLift x) = 1
  rw [hx, map_one]

theorem IsChi.vertical (h : D.IsChi χ) {x : D.lifts} (hx : D.forgetLift x = 1) :
    D.orbitProduct χ x = D.orbitProduct D.normSign x := by
  apply Finset.prod_congr rfl
  intro O _
  obtain ⟨hs, ha⟩ := vertical_lift_coordinate hx O
  by_cases e : D.Symmetric O.out
  · rw [normSign, ite_eq_left e]
    exact h.quadratic _ e _ (hs e)
  · rw [normSign, ite_eq_right e, ha e]
    exact h.toIsCharacterFamily.one _

theorem IsZeta.vertical (h : D.IsZeta ζ) {x : D.lifts} (hx : D.forgetLift x = 1) :
    D.orbitProduct ζ x = 1 := by
  apply Finset.prod_eq_one
  intro O _
  obtain ⟨hs, ha⟩ := vertical_lift_coordinate hx O
  by_cases e : D.Symmetric O.out
  · exact h.trivial _ e _ (hs e)
  · rw [ha e]
    exact h.toIsCharacterFamily.one _

/-- Multiplicative evaluation of a character family on the lift group. -/
def orbitHom (h : D.IsCharacterFamily χ) : D.lifts →* ℂˣ where
  toFun := D.orbitProduct χ
  map_one' := Finset.prod_eq_one fun O _ => h.one O.out
  map_mul' x y := by
    unfold orbitProduct
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun O _ =>
      h.map_mul _ _ (x.property O).1 _ (y.property O).1

theorem orbitProduct_mul (D : CoverDatum F K T R) (χ ζ : R → Kˣ → ℂˣ) (x : D.lifts) :
    D.orbitProduct (χ * ζ) x = D.orbitProduct χ x * D.orbitProduct ζ x := by
  simp only [orbitProduct, Pi.mul_apply, Finset.prod_mul_distrib]

variable [TopologicalSpace F] [TopologicalSpace K]

theorem continuous_orbitProduct (h : D.IsContinuous χ) : Continuous (D.orbitProduct χ) := by
  unfold orbitProduct
  apply continuous_finsetProd
  intro O _
  exact (h O.out).comp_continuous
    ((continuous_apply O).comp (continuous_snd.comp continuous_subtype_val))
    (fun x => (x.property O).1)

/-- The signed product descends directly through the defining relations. -/
theorem IsChi.existsUnique_character (h : D.IsChi χ) (hc : D.IsContinuous χ) :
    ∃! θ, D.HasChiCharacter χ θ := by
  let f : D.SignedLift →* ℂˣ := ((rootsOfUnity 2 ℂ).subtype.comp (MonoidHom.fst _ _)) *
    ((orbitHom h.toIsCharacterFamily).comp (MonoidHom.snd _ _))
  have hk : D.relations ≤ f.ker := by
    apply (Subgroup.closure_le _).mpr
    intro p hp
    change D.TrivialLift p at hp
    change (p.1 : ℂˣ) * D.orbitProduct χ p.2 = 1
    rw [h.vertical hp.1]
    exact hp.2
  let g := QuotientGroup.lift D.relations f hk
  have hg : Continuous g := by
    apply (QuotientGroup.isQuotientMap_mk D.relations).continuous_iff.mpr
    change Continuous (fun p : D.SignedLift => (p.1 : ℂˣ) * D.orbitProduct χ p.2)
    exact (continuous_subtype_val.comp continuous_fst).mul
      ((continuous_orbitProduct hc).comp continuous_snd)
  have hsign : ∀ z, g (D.inl z) = (z : ℂˣ) := by
    intro z
    change (z : ℂˣ) * orbitHom h.toIsCharacterFamily 1 = (z : ℂˣ)
    rw [map_one, mul_one]
  refine ⟨⟨⟨g, hg⟩, hsign⟩, fun p => rfl, ?_⟩
  intro θ hθ
  apply Subtype.ext
  apply DFunLike.ext
  intro y
  obtain ⟨p, rfl⟩ := QuotientGroup.mk'_surjective D.relations y
  exact hθ p

/-- Descent through the map forgetting the orbit coordinates uses only the open
quotient property of this map. -/
theorem IsZeta.existsUnique_character (h : D.IsZeta ζ) (hc : D.IsContinuous ζ)
    (hq : IsOpenQuotientMap D.forgetLift) : ∃! ξ, D.HasZetaCharacter ζ ξ := by
  let f := orbitHom h.toIsCharacterFamily
  have hk : D.forgetLift.ker ≤ f.ker := fun _ hx => h.vertical hx
  let g := D.forgetLift.liftOfSurjective hq.surjective ⟨f, hk⟩
  have he (x : D.lifts) : g (D.forgetLift x) = D.orbitProduct ζ x :=
    D.forgetLift.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hq.surjective)
      ⟨f, hk⟩ x
  have hg : Continuous g := by
    apply hq.isQuotientMap.continuous_iff.mpr
    rw [show g ∘ D.forgetLift = D.orbitProduct ζ from funext he]
    exact continuous_orbitProduct hc
  refine ⟨⟨g, hg⟩, he, ?_⟩
  intro ξ hξ
  apply DFunLike.ext
  intro y
  obtain ⟨x, rfl⟩ := hq.surjective y
  exact (hξ x).trans (he x).symm

theorem character_twist {θ θ' : GenuineCharacter D.inl} {ξ : Lie.AffinePoints T.toGrp F →ₜ* ℂˣ}
    (hθ : D.HasChiCharacter χ θ) (hθ' : D.HasChiCharacter (χ * ζ) θ')
    (hξ : D.HasZetaCharacter ζ ξ) (y : D.DoubleCover) :
    θ'.val y = θ.val y * ξ (D.projection y) := by
  obtain ⟨p, rfl⟩ := QuotientGroup.mk'_surjective D.relations y
  change θ'.val (D.toCover p) = θ.val (D.toCover p) * ξ (D.forgetLift p.2)
  rw [hθ' p, hθ p, hξ p.2, orbitProduct_mul, mul_assoc]

theorem characterFormulas (hq : IsOpenQuotientMap D.forgetLift) : D.CharacterFormulas := by
  refine ⟨fun _ h hc => h.existsUnique_character hc,
    fun _ h hc => h.existsUnique_character hc hq, ?_, ?_⟩
  · intro χ χ' h hc h' hc'
    exact ⟨h'.div h, fun a => (hc' a).div' (hc a)⟩
  · intro χ ζ h hc g gc
    exact ⟨h.mul_zeta g, fun a => (hc a).mul (gc a), fun _ _ _ => character_twist⟩

end CoverDatum

/-- The genuine and ordinary character formulas for a finite admissible signed set. -/
theorem admissibleCharacter : AdmissibleCharacterStatement.{u,v} := by
  intro k L _ _ _ _ _ _ _ S hS _ A _ B
  have : IsAffine S.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus S.toGrp hS
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  exact CoverDatum.characterFormulas B.isOpenQuotientMap_forgetLift

end Langlands.Endoscopy.Cover
