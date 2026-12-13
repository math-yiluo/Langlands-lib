import Langlands.BaseChange.Unitary.PrincipalSeriesJacquetDetection
import Langlands.Representation.Clifford.Twist
import Langlands.Representation.Compact.ProjectionProof
import Langlands.Representation.Induction.ClosedSemidirectFixedVectors
import Langlands.Representation.Induction.StructuralProof
import Langlands.Representation.Jacquet.SmoothTwist
import Langlands.Topology.LocallyProfiniteProof

/-! # From torus-fixed Jacquet vectors to a principal series embedding -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe uG uV

section Abelian

variable {M : Type*} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
  {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- A nonzero finite-dimensional level in a smooth representation of an abelian group
produces a character quotient trivial on the level. -/
theorem exists_unramified_quotient (τ : Representation ℂ M W) (hs : IsSmooth τ)
    (hc : ∀ a b : M, a * b = b * a) (K : OpenSubgroup M) (hK : IsCompact (K : Set M))
    [Module.Finite ℂ (fixedVectors τ K.toSubgroup)] [Nontrivial (fixedVectors τ K.toSubgroup)] :
    ∃ (η : M →* ℂˣ) (f : W →ₗ[ℂ] ℂ), K.toSubgroup ≤ η.ker ∧ f ≠ 0 ∧
      ∀ m w, f (τ m w) = (η m : ℂ) * f w := by
  let E := fixedVectors τ K.toSubgroup
  have hcomm (a b : M) : τ a * τ b = τ b * τ a := by rw [← map_mul, ← map_mul, hc]
  have hstable (m : M) (x : W) (hx : x ∈ E) : τ m x ∈ E := by
    intro k
    change τ k.val (τ m x) = τ m x
    rw [← Module.End.mul_apply, hcomm, Module.End.mul_apply, show τ k.val x = x from hx k]
  let A (m : M) : Module.End ℂ E := (τ m).restrict (hstable m)
  let D (m : M) : Module.End ℂ (Module.Dual ℂ E) := (A m).dualMap
  have hD : ∀ a ∈ Set.range D, ∀ b ∈ Set.range D, a * b = b * a := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro x
    change f (A b (A a x)) = f (A a (A b x))
    apply congrArg f
    exact Subtype.ext (DFunLike.congr_fun (hcomm b a) x.val)
  obtain ⟨ℓ, hℓ, he⟩ := Clifford.exists_common_eigenvector (Set.range D) hD
  choose c hc' using fun m => he (D m) ⟨m, rfl⟩
  have hcℓ (m : M) (x : E) : ℓ (A m x) = c m * ℓ x := DFunLike.congr_fun (hc' m) x
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hℓ
  change ℓ x ≠ 0 at hx
  have hlevel (k : M) (hk : k ∈ K) : c k = 1 := by
    apply mul_right_cancel₀ hx
    rw [← hcℓ, one_mul, show A k x = x from Subtype.ext (x.property ⟨k, hk⟩)]
  let C : M →* ℂ :=
    { toFun := c
      map_one' := hlevel _ K.one_mem
      map_mul' := fun a b => by
        apply mul_right_cancel₀ hx
        rw [← hcℓ, mul_assoc, ← hcℓ, ← hcℓ]
        exact congrArg ℓ (Subtype.ext (DFunLike.congr_fun (map_mul τ a b) x.val)) }
  let P := (Compact.averageMap τ hs K hK).codRestrict E
    (Compact.averageMap_mem_fixedVectors τ hs K hK)
  refine ⟨C.toHomUnits, ℓ.comp P, fun k hk => Units.ext (hlevel k hk), ?_, ?_⟩
  · intro h
    apply hx
    have heq : P x.val = x := Subtype.ext (Compact.averageMap_id τ hs K hK x.val x.property)
    exact (congrArg ℓ heq.symm).trans (DFunLike.congr_fun h x.val)
  · intro m w
    let T : τ.IntertwiningMap τ := ⟨τ m, hcomm m⟩
    have hp : A m (P w) = P (τ m w) := Subtype.ext (DFunLike.congr_fun
      (Compact.averageMap_commute τ τ hs hs K hK T) w)
    exact (congrArg ℓ hp.symm).trans (hcℓ m (P w))

end Abelian

namespace BorelData

/-- Torus-level detection for a Borel with abelian Levi. -/
theorem jacquetDetection {G : Type uG} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (B : BorelData G) : JacquetDetection.{uG,uV} B := by
  intro hcomm V _ _ ρ hs hirr E hfin hnt
  have : NonarchimedeanGroup G :=
    { is_nonarchimedean := fun U hU => by
        obtain ⟨K, -, hKU⟩ := ((Topology.LocallyProfiniteProof.vanDantzig G).mp
          Topology.isLocallyProfinite_of_mathlib).2 U hU
        exact ⟨K, hKU⟩ }
  have hc : ∀ a b : B.borel.M, a * b = b * a := fun a b =>
    Subtype.ext (hcomm _ a.property _ b.property)
  let τ := Jacquet.action ρ B.borel.U B.borel.M B.borel.normalizes
  have hτ : IsSmooth τ := Jacquet.isSmooth_action _ _ _ _ hs
  obtain ⟨η, f, hη, hf, he⟩ := exists_unramified_quotient τ hτ hc B.torusLevel.openSubgroup
    B.torusLevel.isCompact
  let χ : B.UnramifiedCharacter :=
    { toMonoidHom := B.borel.halfModulus⁻¹ * η
      trivial_on_level := by
        intro m hm
        have hδ : B.borel.halfModulus m = 1 :=
          ClosedSemidirect.halfModulus_eq_one_of_mem_compactOpen B.level.openSubgroup
            B.level.isCompact hm
        have hm' : η m = 1 := hη hm
        rw [MonoidHom.mem_ker, MonoidHom.mul_apply, MonoidHom.inv_apply, hδ, hm', inv_one, one_mul] }
  let σ := B.trivialRadical.inducingRepresentation χ.smoothCharacter.toSmoothRep.representation
  let F := f.comp (Jacquet.mk ρ B.borel.U)
  have hF (u : B.borel.U) (m : B.borel.M) (v : V) :
      F (ρ (B.borel.combine u m) v) = σ (B.borel.combine u m) (F v) := by
    rw [B.borel.combine_val, map_mul, Module.End.mul_apply]
    unfold F σ
    rw [LinearMap.comp_apply, Jacquet.mk_apply_subgroup, ← Jacquet.action_mk ρ _ _ B.borel.normalizes,
      he]
    refine Eq.trans ?_ (B.trivialRadical.inducingRepresentation_combine
      χ.smoothCharacter.toSmoothRep.representation u m (F v)).symm
    change _ = (((1 : ℂˣ) : ℂ) * (B.borel.halfModulus m : ℂ)) •
      ((χ.toMonoidHom m : ℂ) • f (Jacquet.mk ρ B.borel.U v))
    rw [Units.val_one, one_mul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Units.val_mul]
    have heq : B.borel.halfModulus m * χ.toMonoidHom m = η m := by
      change _ * (B.borel.halfModulus⁻¹ * η) m = _
      rw [MonoidHom.mul_apply, MonoidHom.inv_apply, mul_inv_cancel_left]
    rw [heq]
  let i : Representation.IntertwiningMap (ρ.comp B.borel.P.subtype) σ :=
    ⟨F, fun p => LinearMap.ext fun v => by
      obtain ⟨⟨u, m⟩, rfl⟩ := B.borel.combine_bijective.surjective p
      exact hF u m v⟩
  have hi : i ≠ 0 := by
    intro hi
    apply hf
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := Jacquet.mk_surjective ρ B.borel.U x
    exact DFunLike.congr_fun hi v
  let e := Induction.smoothFrobeniusEquiv B.borel.P ρ σ hs
  refine ⟨χ, e.symm i, ?_⟩
  exact (Representation.IsIrreducible.injective_or_eq_zero (e.symm i)).resolve_right
    (fun h => hi (e.symm.map_eq_zero_iff.mp h))

end BorelData
end Langlands.BaseChange.Unitary.PrincipalSeries
