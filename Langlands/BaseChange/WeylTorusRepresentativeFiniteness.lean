import Langlands.BaseChange.EllipticWeylIntegration
import Langlands.BaseChange.RegularMatrixCentralizerAlgebraProof
import Langlands.BaseChange.RegularCentralizerAlgebraConjugacyProof
import Langlands.LocalField.BoundedEtaleAlgebraRepresentativesProof
import Langlands.LocalField.FiniteSubextensionsBoundedDegreeProof

/-! # Finitely many rational maximal tori up to conjugacy -/

namespace Langlands.BaseChange.WeylTorus

open JacquetLanglands _root_.Polynomial

universe u

variable {F : Type u} [Field F] {n : ℕ}

private theorem mem_glCentralizer_iff_mem_range {γ : GeneralLinear n F}
    (hγ : IsRegularSemisimple γ) (x : GeneralLinear n F) :
    x ∈ glCentralizer γ ↔ x.val ∈ Set.range (charpolyRootEvaluation γ.val) := by
  rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff,
    (regularMatrixCentralizerAlgebra F n γ.val hγ).2.2.2 x.val]
  exact ⟨fun h => (show Commute x γ from h).map (Units.coeHom _), fun h => Units.ext h.eq⟩

/-- Isomorphic étale centralizer algebras give conjugate rational point subgroups. -/
theorem isConjugate_of_charpolyAlgebraEquiv (T U : WeylTorus F n)
    {γ δ : GeneralLinear n F} (hγ : IsRegularSemisimple γ) (hδ : IsRegularSemisimple δ)
    (hT : glCentralizer γ = T.val) (hU : glCentralizer δ = U.val)
    (e : AdjoinRoot γ.val.charpoly ≃ₐ[F] AdjoinRoot δ.val.charpoly) : T.IsConjugate U := by
  obtain ⟨g, hg⟩ := regularCentralizerAlgebraConjugacy F n γ.val δ.val hγ hδ e
  refine ⟨g, ?_⟩
  rw [← hT, ← hU]
  ext y
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a, ha⟩ := (mem_glCentralizer_iff_mem_range hγ x).mp hx
    apply (mem_glCentralizer_iff_mem_range hδ _).mpr
    refine ⟨e a, ?_⟩
    change _ = g.val * x.val * (g⁻¹).val
    rw [← ha, hg]
  · intro hy
    obtain ⟨b, hb⟩ := (mem_glCentralizer_iff_mem_range hδ y).mp hy
    obtain ⟨a, rfl⟩ := e.surjective b
    let x := (MulAut.conj g).symm y
    have hxy : MulAut.conj g x = y := (MulAut.conj g).apply_symm_apply y
    refine ⟨x, (mem_glCentralizer_iff_mem_range hγ _).mpr ⟨a, ?_⟩, hxy⟩
    have hval : g.val * x.val * (g⁻¹).val = y.val :=
      congrArg (fun z : GeneralLinear n F => z.val) hxy
    exact (Units.mul_right_inj g).mp ((Units.mul_left_inj g⁻¹).mp
      ((hg a).trans (hb.trans hval.symm)))

/-- A set representing the rational conjugacy classes of maximal tori is finite in
characteristic zero. -/
def WeylTorusRepresentativeFinitenessStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ) (S : Set (WeylTorus F n)),
    IsRepresentativeSet S → S.Finite

/-- Compare the characteristic-polynomial algebras with the finite family of étale models. -/
theorem finite_of_isRepresentativeSet : WeylTorusRepresentativeFinitenessStatement.{u} := by
  classical
  intro F _ _ _ _ _ n S hS
  obtain ⟨d, models, _, _, hModel⟩ := LocalField.boundedEtaleAlgebraRepresentatives.{u, u}
    F n (LocalField.finiteSubextensionsBoundedDegree F n)
  choose γ hγ hT using fun T : S => T.val.property
  have hex (T : S) : ∃ j, Nonempty (AdjoinRoot (γ T).val.charpoly ≃ₐ[F] models j) := by
    obtain ⟨hEtale, hdim, _, _⟩ := regularMatrixCentralizerAlgebra F n (γ T).val (hγ T)
    let : Algebra.Etale F (AdjoinRoot (γ T).val.charpoly) := hEtale
    exact hModel _ hdim.le
  choose index he using hex
  have hinj : Function.Injective index := by
    intro T U hi
    obtain ⟨eT⟩ := he T
    obtain ⟨eU⟩ := he U
    rw [hi] at eT
    have hconj := isConjugate_of_charpolyAlgebraEquiv T.val U.val
      (hγ T) (hγ U) (hT T) (hT U) (eT.trans eU.symm)
    obtain ⟨V, _, hUnique⟩ := hS T.val
    exact Subtype.ext ((hUnique T.val ⟨T.property, isConjugate_equivalence.refl _⟩).trans
      (hUnique U.val ⟨U.property, hconj⟩).symm)
  let : Finite S := Finite.of_injective index hinj
  exact Set.toFinite S

end Langlands.BaseChange.WeylTorus
