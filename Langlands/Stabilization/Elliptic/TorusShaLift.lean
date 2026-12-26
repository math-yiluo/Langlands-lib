import Langlands.Stabilization.Elliptic.AdelicTorusArithmetic
import Langlands.ClassFieldTheory.Global.IdeleCoefficientSequence
import Langlands.ClassFieldTheory.Local.FundamentalConsequencesProof

/-! # Restrictions of the arithmetic fundamental class lift to idèles -/

noncomputable section

open NumberField CategoryTheory

namespace Langlands.Stabilization.Elliptic.TorusShaLift

open Global ClassFieldTheory.Global

attribute [local instance] relativeIdeleAction relativeIdeleClassAction

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois F E]

/-- The idèle representation of `Gal(E/F)`. -/
abbrev J := relativeIdeleRepresentation F E

/-- The idèle-class representation of `Gal(E/F)`. -/
abbrev C := relativeIdeleClassRepresentation F E

/-- The quotient by principal idèles. -/
abbrev quot : J (F := F) (E := E) ⟶ C (F := F) (E := E) := ideleQuotientCoefficients F E

variable {H : Type} [Group H] (d : H →* Gal(E/F)) (hd : Function.Injective d)

/-- The idèle cochain transported to the image of an injective homomorphism. -/
def transported (z : H × H → Ideles E) :
    d.range × d.range → Rep.res d.range.subtype (J (F := F) (E := E)) :=
  fun p => Additive.ofMul (z ((MonoidHom.ofInjective hd).symm p.1, (MonoidHom.ofInjective hd).symm p.2))

omit [NumberField F] [NumberField E] [IsGalois F E] in
theorem ofInjective_symm_coe (g : d.range) : d ((MonoidHom.ofInjective hd).symm g) = (g : Gal(E/F)) := by
  have h := congrArg Subtype.val ((MonoidHom.ofInjective hd).apply_symm_apply g)
  rw [MonoidHom.ofInjective_apply] at h
  exact h

omit [NumberField F] [IsGalois F E] in
theorem transported_mem (z : H × H → Ideles E)
    (hz : ∀ k l m, z (k * l, m) * z (k, l) = (d k • z (l, m)) * z (k, l * m)) :
    transported d hd z ∈ groupCohomology.cocycles₂ (Rep.res d.range.subtype (J (F := F) (E := E))) := by
  rw [groupCohomology.mem_cocycles₂_iff]
  intro g h j
  let e := (MonoidHom.ofInjective hd).symm
  have h1 := hz (e g) (e h) (e j)
  change Additive.ofMul (z (e (g * h), e j)) + Additive.ofMul (z (e g, e h)) =
    Additive.ofMul (relativeIdeleAut F E (g : Gal(E/F)) (z (e h, e j))) +
      Additive.ofMul (z (e g, e (h * j)))
  rw [map_mul, map_mul, ← ofMul_mul, ← ofMul_mul, h1, ← ofInjective_symm_coe d hd g]
  rfl

include hd in
/-- If an idèle two-cocycle on `H` lifts the restriction of the arithmetic fundamental class
along an injective `d`, the restriction of the class to the image of `d` lifts to the idèles. -/
theorem exists_lift (z : H × H → Ideles E) (hz : TorusTransfer.CompatibleLift d z) :
    ∃ w : groupCohomology (Rep.res d.range.subtype (J (F := F) (E := E))) 2,
      (groupCohomology.map (MonoidHom.id d.range)
          ((Rep.resFunctor d.range.subtype).map (quot (F := F) (E := E))) 2).hom w =
        (groupCohomology.map d.range.subtype (𝟙 _) 2).hom (arithmeticClasses F E) := by
  obtain ⟨hcoc, y, hy, a, -, ha⟩ := hz
  let e := (MonoidHom.ofInjective hd).symm
  let w0 : groupCohomology.cocycles₂ (Rep.res d.range.subtype (J (F := F) (E := E))) :=
    ⟨transported d hd z, transported_mem d hd z hcoc⟩
  refine ⟨groupCohomology.H2π _ w0, ?_⟩
  rw [← hy, groupCohomology.H2π_comp_map_apply]
  rw [show RelativeIdeleCocycle.cohomologyClass y =
    groupCohomology.H2π (C (F := F) (E := E)) (NormalizedTwoCocycle.toCocycle₂ y) from rfl,
    groupCohomology.H2π_comp_map_apply, groupCohomology.H2π_eq_iff]
  refine ⟨fun g => Additive.ofMul (a (e g)), ?_⟩
  funext ⟨g, h⟩
  have key := ha (e g) (e h)
  rw [ofInjective_symm_coe d hd g, ofInjective_symm_coe d hd h] at key
  have he : e (g * h) = e g * e h := map_mul e g h
  show (Additive.ofMul (relativeIdeleClassAut F E (g : Gal(E/F)) (a (e h))) -
      Additive.ofMul (a (e (g * h))) + Additive.ofMul (a (e g)) :
        Additive (IdeleClassGroup (𝓞 E) E)) =
    Additive.ofMul (QuotientGroup.mk (z (e g, e h))) - Additive.ofMul (y ((g : Gal(E/F)), (h : Gal(E/F))))
  rw [he]
  apply Additive.toMul.injective
  simp only [toMul_add, toMul_sub, toMul_ofMul]
  have key' : (QuotientGroup.mk (z (e g, e h)) : IdeleClassGroup (𝓞 E) E) =
      a (e g) * relativeIdeleClassAut F E (g : Gal(E/F)) (a (e h)) *
        y ((g : Gal(E/F)), (h : Gal(E/F))) / a (e g * e h) :=
    eq_div_of_mul_eq' key
  rw [key']
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div]
  abel

section Finite

open IsDedekindDomain Global.CompletionPadic Global.AdelicFunctoriality ClassFieldTheory.Local
open scoped Global.AdelicFunctoriality.FiniteExtension

attribute [local instance] isGalois_adicCompletion FiniteExtension.local_finite

/-- At a finite place the restriction of the arithmetic class to the decomposition group lifts
to the idèles: the local fundamental cocycle, placed at one place above, is such a lift. -/
theorem exists_lift_finite (v : HeightOneSpectrum (𝓞 F)) (q : HeightOneSpectrum (𝓞 E))
    [q.asIdeal.LiesOver v.asIdeal] :
    ∃ w : groupCohomology (Rep.res (FundamentalClass.decompositionHom v q).range.subtype
        (J (F := F) (E := E))) 2,
      (groupCohomology.map (MonoidHom.id (FundamentalClass.decompositionHom v q).range)
          ((Rep.resFunctor (FundamentalClass.decompositionHom v q).range.subtype).map
            (quot (F := F) (E := E))) 2).hom w =
        (groupCohomology.map (FundamentalClass.decompositionHom v q).range.subtype (𝟙 _) 2).hom
          (arithmeticClasses F E) := by
  have hI := (localRelativeClassFormation.{0} (residuePrime v)).choose_spec.2.1
  obtain ⟨⟨c, hc, -⟩, -⟩ := InvariantFamily.fundamentalClasses_of_relativeImages _ hI.2.1 (padicField v)
    (q.adicCompletion E)
  obtain ⟨z, hz⟩ := CompletionUnitCocycle.cohomologyClass_surjective v q c
  exact exists_lift _ (decompositionHom_injective v q) _
    (TorusTransfer.finite_compatible v q z (hz ▸ hc))

end Finite

section Real

open Galois GaloisCohomology

/-- At a real place below a complex place, assuming the comparison of the global fundamental
class with the sign class, the restriction of the arithmetic class to the decomposition group
lifts to the idèles. -/
theorem exists_lift_real (hreal : RealFundamentalClassStatement.{0})
    (ι : PlaceEmbeddings F (AlgebraicClosure F)) (K : IntermediateField F (AlgebraicClosure F))
    [NumberField K] [IsGalois F K] (w : NumberField.InfinitePlace F) (hw : w.IsReal)
    (hc : (realPlace ι K w).IsComplex) :
    ∃ x : groupCohomology (Rep.res (realRestrictHom ι K w).range.subtype
        (J (F := F) (E := K))) 2,
      (groupCohomology.map (MonoidHom.id (realRestrictHom ι K w).range)
          ((Rep.resFunctor (realRestrictHom ι K w).range.subtype).map
            (quot (F := F) (E := K))) 2).hom x =
        (groupCohomology.map (realRestrictHom ι K w).range.subtype (𝟙 _) 2).hom
          (arithmeticClasses F K) :=
  exists_lift _ (TorusTransfer.real_restrict_injective ι K w hw hc) _
    (TorusTransfer.real_compatible ι K w hreal hw hc)

end Real

end Langlands.Stabilization.Elliptic.TorusShaLift
