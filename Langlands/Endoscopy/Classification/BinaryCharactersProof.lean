import Langlands.Endoscopy.Classification.BinaryCharacters
import Langlands.Endoscopy.Classical.EvenOrthogonalBinary
import Langlands.Endoscopy.Parameter.WeilSpectrumProof
import Langlands.Representation.Exponents.DualEigenfunctionalExistence
import Langlands.Representation.Compact.Definitions
import Langlands.Representation.FiniteVectors
import Langlands.Analysis.EndomorphismPowerBound
import Mathlib.Analysis.Normed.Ring.Finite

/-! # From binary torus weights to the character quotient -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Correspondence Langlands.Weil.Local Parameter LocalKind EvenOrthogonal

universe u v w i g r o a

private theorem restrict_commute {H : LocalGroup.{g}} (ha : H.AbelianIndexTwo)
    {V : Type r} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ H.X V) :
    ∀ s t, Commute (ρ.comp H.identity.toSubgroup.subtype s)
      (ρ.comp H.identity.toSubgroup.subtype t) := by
  intro s t
  let σ := ρ.comp H.identity.toSubgroup.subtype
  change σ s * σ t = σ t * σ s
  rw [← map_mul, ← map_mul, ha.2 s t]

/-- The translates of an eigenline span the irreducible model. This gives
finite dimensionality before passing to the dual action. -/
theorem LocalGroup.ContainsLine.toQuotient {H : LocalGroup.{g}} {j : H.Irr.{g,r}}
    {χ : H.identity.toSubgroup →* ℂˣ} (hl : H.ContainsLine j χ)
    (ha : H.AbelianIndexTwo) (hn : ∀ t, ‖(χ t : ℂ)‖ = 1) :
    CharacterQuotient H.identity.toSubgroup (H.model j).representation := by
  obtain ⟨v, hv, he⟩ := hl
  let U := H.identity.toSubgroup
  let ρ := (H.model j).representation
  have hi : ρ.IsIrreducible := j.val.exists_eq.choose_spec.1
  have : U.FiniteIndex := ⟨by rw [show U.index = 2 from ha.1]; decide⟩
  let T := Set.range fun q : H.X ⧸ U => ρ q.out v
  have ht : Submodule.span ℂ T = ⊤ := by
    apply top_unique
    rw [← span_range_orbit_eq_top hi hv]
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    change ρ g v ∈ Submodule.span ℂ T
    obtain ⟨h,hh⟩ := QuotientGroup.mk_out_eq_mul U g
    have hg : g = (QuotientGroup.mk g : H.X ⧸ U).out * (h⁻¹ : U).val := by
      rw [hh, Subgroup.coe_inv, mul_inv_cancel_right]
    rw [hg, map_mul, Module.End.mul_apply, show ρ (h⁻¹ : U).val v = _ from he h⁻¹,
      map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  have hfd : FiniteDimensional ℂ (Submodule.span ℂ T) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  rw [ht] at hfd
  have : FiniteDimensional ℂ (H.model j) := Module.Finite.equiv Submodule.topEquiv
  obtain ⟨f, hf, hχ⟩ := DualEigenfunctional.exists_dual_eigenvector
    (ρ.comp U.subtype) (restrict_commute ha ρ) (fun t => (χ t : ℂ)) hv
    (fun t => Module.End.eigenspace_le_maxGenEigenspace
      (Module.End.mem_eigenspace_iff.mpr (he t)))
  exact ⟨χ, f, hn, hf, hχ⟩

private theorem compact_quotient (H : LocalGroup.{g}) (ha : H.AbelianIndexTwo)
    (hk : IsCompact (H.identity : Set H.X)) (j : H.Irr.{g,r}) :
    CharacterQuotient H.identity.toSubgroup (H.model j).representation := by
  let ρ := (H.model j).representation
  let σ := ρ.comp H.identity.toSubgroup.subtype
  have hi : ρ.IsIrreducible := j.val.exists_eq.choose_spec.1
  have : Nontrivial (H.model j) := IsSimpleModule.nontrivial (MonoidAlgebra ℂ H.X) ρ.asModule
  obtain ⟨x,hx⟩ := exists_ne (0 : H.model j)
  have hfin (z : H.model j) : (Set.range fun t => σ t z).Finite :=
    Set.finite_coe_iff.mp (Compact.finite_orbit_of_smooth ρ j.property.1 H.identity hk z)
  let S := FiniteVectors.orbitSubrepresentation σ x
  have : FiniteDimensional ℂ S.toSubmodule := FiniteDimensional.span_of_finite ℂ (hfin x)
  have : Nontrivial S.toSubmodule :=
    ⟨⟨⟨x, FiniteVectors.self_mem_orbitSpan σ x⟩, 0, fun h => hx (congrArg Subtype.val h)⟩⟩
  have hc : ∀ g h, Commute (S.toRepresentation g) (S.toRepresentation h) := by
    intro g h
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    exact LinearMap.congr_fun (restrict_commute ha ρ g h).eq s.val
  obtain ⟨y, hy, he⟩ := EndomorphismBound.exists_common_eigenvector S.toRepresentation hc
  obtain ⟨χ, hχ⟩ := EndomorphismBound.exists_character_of_forall_eigen S.toRepresentation hy he
  have hy' : y.val ≠ 0 := fun e => hy (Subtype.ext e)
  have hχ' (t) : σ t y.val = (χ t : ℂ) • y.val := congrArg Subtype.val (hχ t)
  have hl : H.ContainsLine j χ := ⟨y.val, hy', hχ'⟩
  apply hl.toQuotient ha
  have hf : (Set.range χ).Finite := by
    apply Set.Finite.of_finite_image (f := fun z : ℂˣ => (z : ℂ) • y.val)
    · apply (hfin y.val).subset
      rintro _ ⟨_, ⟨t,rfl⟩,rfl⟩
      exact ⟨t,hχ' t⟩
    · exact fun _ _ _ _ heq => Units.ext (smul_left_injective ℂ hy' heq)
  have : Finite χ.range := Set.finite_coe_iff.mpr hf
  intro t
  let f := (Units.coeHom ℂ).comp χ.range.subtype
  exact (f.isOfFinOrder (isOfFinOrder_of_finite (χ.rangeRestrict t))).norm_eq_one

theorem binaryCharacters : BinaryCharactersStatement.{u,v,w,i,g,r,o,a} := by
  refine ⟨?_, compact_quotient, ?_⟩
  · intro p hp F H d s hs identify
    have : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
    obtain ⟨e,he⟩ := EvenOrthogonal.binary F.Carrier d s hs
    exact ⟨⟨d,s,hs,identify,e,fun t => (he t).1,fun t => (he t).2⟩⟩
  · intro p hp F L e ψ ha hlines
    obtain ⟨D,A,_,hl⟩ := hlines
    refine ⟨?_, fun hn => (hn ha).elim⟩
    intro _ k
    obtain ⟨χ,hχ,he⟩ := hl k
    apply hχ.toQuotient ha
    let r : localWeilGroup F →* ComplexGL 2 :=
      A.val.comp ((MonoidHom.inl _ SL₂).comp (weilIn nonarchimedean _))
    obtain ⟨h,hh⟩ := WeilSpectrumProof.exists_core_of_isCompact.{0} r A.property.2
    intro t
    obtain ⟨b,rfl⟩ := D.identify.surjective t
    obtain ⟨a,rfl⟩ := D.chart.surjective b
    obtain ⟨w,rfl⟩ := reciprocityHom_surjective F e a
    exact WeilSpectrumProof.norm_eq_one_of_hasEigenvalue h _ (hh w) (he w)

end Langlands.Endoscopy.Classification
