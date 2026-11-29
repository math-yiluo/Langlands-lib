import Langlands.BushnellKutzko.CoinductionAtFiniteIndex
import Langlands.BushnellKutzko.ExtensionFromInducedDegree
import Langlands.Representation.Category.FiniteIndexRestriction
import Mathlib.LinearAlgebra.DFinsupp

/-! # Extracting an intermediate extension from an inducing comparison -/

noncomputable section

namespace Langlands.BushnellKutzko

open Representation
open scoped MonoidAlgebra

universe uG uV uW uX

section SimpleSummand

variable {G : Type uG} [Group G] {L : Subgroup G}
  {W : Type uW} [AddCommGroup W] [Module ℂ W]
  {X : Type uX} [AddCommGroup X] [Module ℂ X]

/-- A nonzero map into the restriction of a semisimple representation has a
nonzero projection onto the restriction of a simple summand. -/
theorem exists_simple_summand_receiving_intertwiner
    (π : Representation ℂ G W) [IsSemisimpleModule ℂ[G] π.asModule]
    (α : Representation ℂ L X) (f : α.IntertwiningMap (π.comp L.subtype)) (hf : f ≠ 0) :
    ∃ (S : Subrepresentation π), S.toRepresentation.IsIrreducible ∧
      ∃ p : π.IntertwiningMap S.toRepresentation,
        (∀ v : S.toSubmodule, p v.val = v) ∧
        ∃ g : α.IntertwiningMap (S.toRepresentation.comp L.subtype), g ≠ 0 := by
  classical
  obtain ⟨s, hi, htop, hsimple⟩ :=
    IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top ℂ[G] π.asModule
  let S (a : s) := Subrepresentation.ofSubmodule' a.val
  have hind := (sSupIndep_iff s).mp hi
  have hsup : (⨆ a : s, a.val) = ⊤ := (sSup_eq_iSup' s).symm.trans htop
  let e := hind.linearEquiv hsup
  have hS (a : s) : (S a).toRepresentation.IsIrreducible := by
    apply Langlands.FiniteIndexRestriction.isIrreducible_toRepresentation_of_isAtom
    exact (Subrepresentation.subrepresentationSubmoduleOrderIso.isAtom_iff (S a)).mp
      (isSimpleModule_iff_isAtom.mp (hsimple _ a.2))
  let incl (a : s) : (S a).toRepresentation.IntertwiningMap π :=
    ⟨(S a).toSubmodule.subtype, fun _ => rfl⟩
  let I (a : s) : (S a).toRepresentation.asModule ≃ₗ[ℂ[G]] a.val :=
    LinearEquiv.ofBijective
      ((IntertwiningMap.equivLinearMapAsModule _ _ (incl a)).codRestrict a.val (fun v => v.2))
      ⟨fun _ _ h => Subtype.ext (congrArg Subtype.val h), fun v => ⟨⟨v.1, v.2⟩, rfl⟩⟩
  let p (a : s) : π.IntertwiningMap (S a).toRepresentation :=
    (IntertwiningMap.equivLinearMapAsModule _ _).symm
      ((I a).symm.toLinearMap ∘ₗ DFinsupp.lapply a ∘ₗ e.symm.toLinearMap)
  have hp (a : s) (v : (S a).toSubmodule) : p a v.val = v := by
    apply (I a).injective
    change (I a) ((I a).symm (e.symm v.val a)) = I a v
    rw [LinearEquiv.apply_symm_apply, hind.linearEquiv_symm_apply hsup v.2, DFinsupp.single_eq_same]
    rfl
  have hne : ∃ x, f x ≠ 0 := by
    by_contra! h
    exact hf (IntertwiningMap.ext (LinearMap.ext h))
  obtain ⟨x, hx⟩ := hne
  have hz : e.symm (f x) ≠ 0 := fun h => hx (e.symm.map_eq_zero_iff.mp h)
  obtain ⟨a, ha⟩ : ∃ a, e.symm (f x) a ≠ 0 := by
    by_contra! h
    exact hz (DFinsupp.ext h)
  let q : IntertwiningMap (π.comp L.subtype) ((S a).toRepresentation.comp L.subtype) :=
    ⟨(p a).toLinearMap, fun l => (p a).isIntertwining' l⟩
  refine ⟨S a, hS a, p a, hp a, q.comp f, ?_⟩
  intro h
  have hq : (I a).symm (e.symm (f x) a) = 0 := congrArg (fun m => m x) h
  exact ha ((I a).symm.map_eq_zero_iff.mp hq)

end SimpleSummand

section Comparison

variable {G : Type uG} [Group G] {H A P L : Subgroup G}
  {V : Type uV} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {W : Type uW} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {X : Type uX} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]

set_option maxHeartbeats 1000000 in
omit [FiniteDimensional ℂ X] in
/-- When a representation `α` of `L ≤ H` maps nontrivially into the restriction of an induced
representation, uniqueness over `α` supplies the split copy needed for the extension. -/
theorem exists_extension_of_inducing_comparison_of_map [A.FiniteIndex] [P.FiniteIndex]
    (hHA : H ≤ A) (hLH : L ≤ H)
    (η : Representation ℂ H V) (σ : Representation ℂ P W) (α : Representation ℂ L X)
    (hα : ∃ f : α.IntertwiningMap ((coind P.subtype σ).comp L.subtype), f ≠ 0)
    (hsem : IsSemisimpleModule ℂ[H]
      (Representation.asModule ((coind P.subtype σ).comp H.subtype)))
    (huniq : ∀ (S : Subrepresentation ((coind P.subtype σ).comp H.subtype :
        Representation ℂ H (coindV P.subtype σ))),
      Representation.IsIrreducible (k := ℂ) (G := H) (V := S.toSubmodule) S.toRepresentation →
      (∃ f : α.IntertwiningMap (S.toRepresentation.comp (Subgroup.inclusion hLH)), f ≠ 0) →
      Nonempty (η.Equiv S.toRepresentation))
    (hsupport : ∀ x, Intertwines η η x → x ∈ A)
    (hdegree : P.index * Module.finrank ℂ W = A.index * Module.finrank ℂ V) :
    ∃ κ : Representation ℂ A V, κ.comp (Subgroup.inclusion hHA) = η ∧
      Nonempty ((coind P.subtype σ).Equiv (coind A.subtype κ)) := by
  let π := coind P.subtype σ
  let πH : Representation ℂ H (coindV P.subtype σ) := π.comp H.subtype
  let D : Subgroup H := L.subgroupOf H
  let d : D ≃* L := Subgroup.subgroupOfEquivOfLe hLH
  let αD : Representation ℂ D X := α.comp d.toMonoidHom
  let _ : FiniteDimensional ℂ (coindV P.subtype σ) := finiteDimensional_coind_of_finiteIndex σ
  let _ : IsSemisimpleModule ℂ[H] πH.asModule := hsem
  obtain ⟨f, hf⟩ := hα
  let fD : αD.IntertwiningMap (πH.comp D.subtype) :=
    ⟨f.toLinearMap, fun g => f.isIntertwining' (d g)⟩
  have hfD : fD ≠ 0 := fun h => hf (IntertwiningMap.ext
    (congrArg (fun m : αD.IntertwiningMap (πH.comp D.subtype) => m.toLinearMap) h))
  obtain ⟨S, hS, p, hp, g, hg⟩ := exists_simple_summand_receiving_intertwiner πH αD fD hfD
  let gL : α.IntertwiningMap (S.toRepresentation.comp (Subgroup.inclusion hLH)) :=
    ⟨g.toLinearMap, fun l => by
      have hl := g.isIntertwining' (d.symm l)
      change g.toLinearMap ∘ₗ α (d (d.symm l)) =
        S.toRepresentation (Subgroup.inclusion hLH l) ∘ₗ g.toLinearMap at hl
      change g.toLinearMap ∘ₗ α l =
        S.toRepresentation (Subgroup.inclusion hLH l) ∘ₗ g.toLinearMap
      simpa only [MulEquiv.apply_symm_apply] using hl⟩
  have hgL : gL ≠ 0 := fun h => hg (IntertwiningMap.ext
    (congrArg (fun m : α.IntertwiningMap
      (S.toRepresentation.comp (Subgroup.inclusion hLH)) => m.toLinearMap) h))
  obtain ⟨e⟩ := huniq S hS ⟨gL, hgL⟩
  let incl : S.toRepresentation.IntertwiningMap πH :=
    ⟨S.toSubmodule.subtype, fun _ => rfl⟩
  let i := incl.comp e.toIntertwiningMap
  let r := e.symm.toIntertwiningMap.comp p
  have hri (v : V) : r (i v) = v := by
    change e.symm (p (e v).val) = v
    rw [hp, e.symm_apply_apply]
  have hdim : Module.finrank ℂ (coindV P.subtype σ) = A.index * Module.finrank ℂ V :=
    (finrank_coind_of_finiteIndex σ).trans hdegree
  obtain ⟨κ, hk, he, -⟩ :=
    extensionFromInducedDegree G H A hHA V (coindV P.subtype σ) η π i r hri hsupport hdim
  exact ⟨κ, hk, he⟩

/-- When a transferred constituent occurs in an induced representation, uniqueness
over the transferred constituent supplies the split copy needed for the extension. -/
theorem exists_extension_of_inducing_comparison [A.FiniteIndex] [P.FiniteIndex]
    (hHA : H ≤ A) (hLH : L ≤ H)
    (η : Representation ℂ H V) (σ : Representation ℂ P W) (α : Representation ℂ L X)
    (hα : Intertwines α σ (1 : G))
    (hsem : IsSemisimpleModule ℂ[H]
      (Representation.asModule ((coind P.subtype σ).comp H.subtype)))
    (huniq : ∀ (S : Subrepresentation ((coind P.subtype σ).comp H.subtype :
        Representation ℂ H (coindV P.subtype σ))),
      Representation.IsIrreducible (k := ℂ) (G := H) (V := S.toSubmodule) S.toRepresentation →
      (∃ f : α.IntertwiningMap (S.toRepresentation.comp (Subgroup.inclusion hLH)), f ≠ 0) →
      Nonempty (η.Equiv S.toRepresentation))
    (hsupport : ∀ x, Intertwines η η x → x ∈ A)
    (hdegree : P.index * Module.finrank ℂ W = A.index * Module.finrank ℂ V) :
    ∃ κ : Representation ℂ A V, κ.comp (Subgroup.inclusion hHA) = η ∧
      Nonempty ((coind P.subtype σ).Equiv (coind A.subtype κ)) :=
  exists_extension_of_inducing_comparison_of_map hHA hLH η σ α
    (exists_intertwiner_to_coind_of_intertwines α σ hα) hsem huniq hsupport hdegree

end Comparison

end Langlands.BushnellKutzko
