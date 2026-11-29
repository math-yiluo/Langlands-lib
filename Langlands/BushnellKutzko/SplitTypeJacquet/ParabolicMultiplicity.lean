import Langlands.BushnellKutzko.SplitTypeJacquet.CoinductionTransfer
import Langlands.BushnellKutzko.SplitTypeJacquet.FiniteMackey
import Langlands.BushnellKutzko.SplitTypeJacquet.FiniteReorder
import Langlands.BushnellKutzko.SplitTypeJacquet.MultiplicitySpace
import Langlands.Representation.Clifford.Classes
import Langlands.Representation.Compact.AdmissibleFiniteMultiplicityProof
import Langlands.Representation.Smooth.Transfer.PullbackProof

/-! # Parabolic intertwiners into the multiplicity space of a quotient -/

noncomputable section

open Representation
open Langlands.GeneralLinear Langlands.FiniteGeneralLinear
open Langlands.CuspidalSupport.HomBound (intertwiningMapLinearCongr)

namespace Langlands.BushnellKutzko.SplitTypeJacquet

section Admissibility

variable {G D : Type*} [Group G] [TopologicalSpace G] [Group D]
  {W V : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]

/-- For a quotient with open kernel, the multiplicity space of a smooth finite-dimensional
representation in an admissible representation is finite-dimensional. -/
theorem finite_multiplicitySpace_of_isAdmissible
    (κ : Representation ℂ G W) (π : Representation ℂ G V) (q : G →* D)
    (hq : IsOpen (q.ker : Set G)) (hκ : IsSmooth κ) [Module.Finite ℂ W]
    (hπ : IsAdmissible π) : Module.Finite ℂ (MultiplicitySpace κ π q) := by
  let K : OpenSubgroup G := ⟨q.ker, hq⟩
  let κK : Representation ℂ q.ker W := κ.comp q.ker.subtype
  let πK := π.comp q.ker.subtype
  have hκK : IsSmooth κK := isSmooth_comp q.ker.subtype continuous_subtype_val hκ
  have hπK : IsAdmissible πK :=
    Renard.CompactRepresentation.isAdmissible_restrict_openSubgroup (SmoothRep.of π hπ.1) hπ K
  let : Module.Finite ℂ κK.asModule := Module.Finite.equiv κK.asModuleEquiv.symm
  have hfin : Module.Finite (MonoidAlgebra ℂ q.ker) κK.asModule :=
    Module.Finite.of_restrictScalars_finite ℂ _ _
  let := finite_intertwiningMap_of_finiteType κK πK hκK hfin hπK
  exact Module.Finite.equiv (multiplicitySpaceEquiv κ π q).symm

end Admissibility

section Transfer

variable {k : Type*} [Field k] [Finite k] {n : ℕ}
  {X : Type*} [AddCommGroup X] [Module ℂ X] [Module.Finite ℂ X]

local notation "GL" => GeneralLinear n k

/-- A parabolic Hom space computed with a conjugated inclusion into `GL_n(k)` can be
computed with the standard inclusion and a finite coordinate model of the same target. -/
def parabolicHomModelEquiv (ρ : Representation ℂ GL X)
    (D : HarishChandraDatum n k) (t : GL) :
    (parabolicRep D).IntertwiningMap
      (ρ.comp ((MulAut.conj t).toMonoidHom.comp (D.shape.parabolic k).subtype)) ≃ₗ[ℂ]
    (parabolicRep D).IntertwiningMap
      ((FiniteRep.ofRepresentation ρ).ρ.comp (D.shape.parabolic k).subtype) :=
  intertwiningMapLinearCongr (Representation.Equiv.refl (parabolicRep D))
    (Clifford.equivComp
      ((Clifford.conjCompEquiv ρ t (MulAut.conj t).toMonoidHom (fun _ => rfl)).trans
        (FiniteRep.modelEquiv ρ)) (D.shape.parabolic k).subtype)

variable {G P P' : Type*} [Group G] [Group P] [Group P']
  {W V : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]

/-- A nonzero tensor-type intertwiner on one parabolic pullback gives one on another
parabolic pullback with the same cuspidal label multiset. Both Hom spaces use the same finite
multiplicity space. Each parabolic may be included into the common quotient by a conjugate
of its standard inclusion. -/
theorem exists_tprodIntertwiner_of_labels_eq
    (κ : Representation ℂ G W) (π : Representation ℂ G V) (q : G →* GL)
    (hq : Function.Surjective q) [Module.Finite ℂ (MultiplicitySpace κ π q)]
    (D D' : HarishChandraDatum n k) (hlabels : D.labels = D'.labels)
    (i : P →* G) (s : P →* D.shape.parabolic k) (hs : Function.Surjective s)
    (t : GL)
    (hcomm : ((MulAut.conj t).toMonoidHom.comp (D.shape.parabolic k).subtype).comp s =
      q.comp i)
    (hker : q.ker ≤ i.range)
    (i' : P' →* G) (s' : P' →* D'.shape.parabolic k) (hs' : Function.Surjective s')
    (t' : GL)
    (hcomm' : ((MulAut.conj t').toMonoidHom.comp (D'.shape.parabolic k).subtype).comp s' =
      q.comp i')
    (hker' : q.ker ≤ i'.range)
    (f : IntertwiningMap (tprod (κ.comp i) ((parabolicRep D).comp s)) (π.comp i))
    (hf : f ≠ 0) :
    ∃ f' : IntertwiningMap (tprod (κ.comp i') ((parabolicRep D').comp s')) (π.comp i'), f' ≠ 0 := by
  let ρ := multiplicityRep κ π q hq
  let e := (multiplicityCurry κ π q hq i s hs _
    ((MulAut.conj t).injective.comp Subtype.val_injective) hcomm hker (parabolicRep D)).trans
    (parabolicHomModelEquiv ρ D t)
  let e' := (multiplicityCurry κ π q hq i' s' hs' _
    ((MulAut.conj t').injective.comp Subtype.val_injective) hcomm' hker' (parabolicRep D')).trans
    (parabolicHomModelEquiv ρ D' t')
  have hpos := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mpr
    ⟨e f, (LinearEquiv.map_ne_zero_iff e).mpr hf⟩
  have hdim := finrank_parabolicHom_eq_of_labels_eq D D' hlabels (FiniteRep.ofRepresentation ρ)
  change Module.finrank ℂ ((parabolicRep D).IntertwiningMap
    ((FiniteRep.ofRepresentation ρ).ρ.comp (D.shape.parabolic k).subtype)) =
    Module.finrank ℂ ((parabolicRep D').IntertwiningMap
    ((FiniteRep.ofRepresentation ρ).ρ.comp (D'.shape.parabolic k).subtype)) at hdim
  rw [hdim] at hpos
  obtain ⟨f', hf'⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mp hpos
  exact ⟨e'.symm f', (LinearEquiv.map_ne_zero_iff e'.symm).mpr hf'⟩

end Transfer

end Langlands.BushnellKutzko.SplitTypeJacquet
