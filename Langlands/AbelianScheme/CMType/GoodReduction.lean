import Langlands.AbelianScheme.PotentialSemistableReductionProof
import Langlands.AbelianScheme.AbelianReductionProof
import Langlands.AbelianScheme.NeronTorusRank
import Langlands.AbelianScheme.NeronModelHomExtension
import Langlands.AbelianScheme.LieOrderBaseChange
import Langlands.Algebra.IntegralOrderExtension
import Langlands.Shimura.PEL.HarrisTaylorCMDivisionTorus
import Mathlib.CategoryTheory.Conj

/-! # Potential good reduction with a full ring of integers action -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Langlands.GroupScheme
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

namespace Langlands.AbelianScheme.CM

/-- Conjugate the action by a change of model. -/
def transport {S : Scheme} {A B : AbelianScheme S} (e : A ≅ B) : End A →+* End B where
  __ := e.conj.toMonoidHom
  map_zero' := by apply End.ext; simp
  map_add' f g := by
    apply End.ext
    change e.inv ≫ (f.asHom + g.asHom) ≫ e.hom =
      (e.inv ≫ f.asHom ≫ e.hom) + (e.inv ≫ g.asHom ≫ e.hom)
    rw [Preadditive.add_comp, Preadditive.comp_add]

theorem transport_hom {S : Scheme} {A B : AbelianScheme S} (e : A ≅ B) (a : End A) :
    a.asHom ≫ e.hom = e.hom ≫ (transport e a).asHom := by
  change _ = e.hom ≫ e.inv ≫ a.asHom ≫ e.hom
  rw [Iso.hom_inv_id_assoc]

/-- Descend relations along an injective homomorphism. -/
theorem liftAction {O R T : Type*} [Ring O] [Ring R] [Ring T]
    (f : R →+* T) (hf : Function.Injective f) (a : O →+* T)
    (h : ∀ x, ∃ y, f y = a x) : ∃ b : O →+* R, ∀ x, f (b x) = a x := by
  choose b hb using h
  exact ⟨{ toFun := b
           map_zero' := hf (by rw [hb, map_zero, map_zero])
           map_one' := hf (by rw [hb, map_one, map_one])
           map_add' := fun x y => hf (by rw [hb, map_add, map_add, hb, hb])
           map_mul' := fun x y => hf (by rw [hb, map_mul, map_mul, hb, hb]) }, hb⟩

variable {L : Type} [Field L] [NumberField L]

private theorem small_representation {M : Type*} [AddCommGroup M] [Module ℚ M]
    [Module.Finite ℚ M] (a : 𝓞 L →+* Module.End ℚ M)
    (h : Module.finrank ℚ M < Module.finrank ℚ L) : Subsingleton M := by
  let O := integralClosure ℤ L
  let : Submodule.IsLattice ℚ O.toSubmodule := by
    constructor
    · exact Module.Finite.iff_fg.mp (inferInstanceAs (Module.Finite ℤ (𝓞 L)))
    · apply top_unique
      rw [← (integralBasis L).span_eq]
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      rw [integralBasis_apply]
      exact (RingOfIntegers.basis L i).property
  let ρ := IntegralOrderExtension.extend (O := O) (RingOfIntegers.basis L) a
  let : Module L M := Module.compHom M ρ.toRingHom
  let : IsScalarTower ℚ L M := ⟨fun q b m => by
    change ρ (q • b) m = q • ρ b m
    rw [Algebra.smul_def, map_mul, ρ.commutes]
    rfl⟩
  by_contra! hM
  let : Module.Finite L M := Module.Finite.of_restrictScalars_finite ℚ L M
  have := Module.finrank_pos (R := L) (M := M)
  rw [← Module.finrank_mul_finrank ℚ L M] at h
  exact h.not_ge (Nat.le_mul_of_pos_right _ this)

variable {V K : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [Field K] [Algebra V K] [IsFractionRing V K]

private theorem generic_bijective (G : AbelianScheme (Spec (.of V)))
    (h : NeronModelInfra.NeronModelPropertyBundle V K G.X.hom) :
    Function.Bijective (baseChangeEnd (Spec.algebraMap V K) G) := by
  constructor
  · intro f g hfg
    apply End.ext
    apply Additive.toMul.injective
    apply Grp.hom_ext
    exact genericFibre_map_injective K (congrArg (fun t => (groupHom (End.asHom t)).hom.hom) hfg)
  · intro ψ
    obtain ⟨F, hF⟩ := baseChange_map_surjective_of_neronModelPropertyBundle K G.toGrp G.toGrp h
      (groupHom ψ.asHom)
    exact ⟨End.of (Additive.ofMul F), congrArg (fun f => End.of (Additive.ofMul f)) hF⟩

/-- A field of degree greater than the dimension excludes a toric part. -/
theorem goodReduction (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Algebra V K] [IsFractionRing V K] (A : AbelianScheme (Spec (.of K)))
    (a : 𝓞 L →+* End A) {d : ℕ} (hd : A.HasRelativeDimension d)
    (hlt : d < Module.finrank ℚ L) :
    ∃ (E : FiniteDvrExtension V K) (G : AbelianScheme (Spec (.of E.ring)))
      (b : 𝓞 L →+* End G) (e : (baseChange (Spec.algebraMap K E.fractionField)).obj A ≅
        (baseChange (Spec.algebraMap E.ring E.fractionField)).obj G),
      G.HasRelativeDimension d ∧ ∀ x, ((baseChange (Spec.algebraMap K E.fractionField)).map
        (a x).asHom) ≫ e.hom = e.hom ≫ (baseChange (Spec.algebraMap E.ring E.fractionField)).map
          (b x).asHom := by
  obtain ⟨E, N, J, i, hi, ⟨P⟩⟩ := potentialSemistableReduction V K A
  let u := Spec.algebraMap K E.fractionField
  let A' := (baseChange u).obj A
  have hd' := hasRelativeDimension_baseChange A d hd u
  let M := ℚ ⊗[ℤ] cocharacterLattice N.geometricSpecialFibre
  let : Module.Finite ℚ M := P.finite_rationalCocharacters i hi
  have hdim : Module.finrank ℚ M = P.torusRank := P.finrank_rationalCocharacters i hi
  let c := Shimura.HarrisTaylor.neronFibreCocharacterAction E.fractionField N.group N.property
    N.genericIso (geometricSpecialPoint E.ring)
  let a' := baseChangeOrderAction u A a
  let : Subsingleton M := small_representation
    (c.toRingHom.comp ((Rationalization.ofEnd A').comp a'))
    (by rw [hdim]; exact lt_of_le_of_lt (N.torusRank_le hd' i hi P) hlt)
  have hz : P.torusRank = 0 := hdim.symm.trans (Module.finrank_zero_of_subsingleton (R := ℚ) (M := M))
  obtain ⟨hp, hc⟩ := abelianReduction E.ring E.fractionField A' N J i hi
    (P.isProper_of_torusRank_eq_zero hz)
  let G := N.toAbelianScheme hp hc
  let e := N.toAbelianSchemeGenericIso hp hc
  have hbij := generic_bijective G (K := E.fractionField) N.property
  obtain ⟨b, hb⟩ := liftAction _ hbij.1 ((transport e).comp a') (fun x => hbij.2 _)
  refine ⟨E, G, b, e, N.smoothOfRelativeDimension hd', fun x => ?_⟩
  change (a' x).asHom ≫ e.hom = e.hom ≫
    (baseChangeEnd (Spec.algebraMap E.ring E.fractionField) G (b x)).asHom
  rw [hb]
  exact transport_hom e (a' x)

end Langlands.AbelianScheme.CM
