import Langlands.Ngo.Local.CentreCokernel
import Langlands.Ngo.Local.DiagonalComponentsProof
import Langlands.Ngo.Local.TameCentreImageProof

/-! # Proof of the cokernel description using geometric components -/

noncomputable section

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open Langlands.LocalField.TameLaurent Representation Multiplicative

universe u v t r

section

variable {K : Type v} {L : Type r} [Field K] [Field L]
  [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
  [IsScalarTower (PowerSeries K) (LaurentSeries K) L]
  [FiniteDimensional (LaurentSeries K) L] {c : Coordinates K L} {ζ : Kˣ}
  {σ : L ≃ₐ[LaurentSeries K] L}
  (D : BasedDatum.{u,v,v}) {I : Type t} [Group I] {w : I →* D.datum.weylGroup}
  {s : D.datum.weylGroup}
  (hζ : IsPrimitiveRoot (ζ : K) (Module.finrank (LaurentSeries K) L))
  (hs : Subgroup.zpowers s = w.range) (hn : s ^ Module.finrank (LaurentSeries K) L = 1)
  {f : tameTorus s.val.weightMap σ →* Multiplicative (cocharacterRep D w).Coinvariants}
  (hf : IsTameQuotient D s σ c ζ w f)

local notation "degL" => Module.finrank (LaurentSeries K) L
local notation "A" => Representation.Coinvariants (cocharacterRep D w)
local notation "B" => Representation.Coinvariants (characterRep D w)

include hζ hs hn hf in
theorem tameFixed_class
    (e : Multiplicative (Submodule.torsion ℤ A) ≃* DiagonalComponents K B)
    (he : ∀ (y : D.Y) (x : D.X) (hy : Coinvariants.mk (cocharacterRep D w) y ∈ Submodule.torsion ℤ A)
        (hx : Coinvariants.mk (characterRep D w) x ∈ Submodule.torsion ℤ B),
      e (ofAdd ⟨_, hy⟩) (ofAdd ⟨_, hx⟩) =
        ζ ^ D.datum.toLinearMap (cyclicWeight s.val.weightMap degL x) y)
    (χ : Multiplicative B →* Kˣ) :
    ofAdd (e.symm (diagonalComponentProjection K B χ)).toAdd.val = f (tameFixed D w s hs σ χ) := by
  let _ : NeZero degL := ⟨Module.finrank_pos.ne'⟩
  let a := e.symm (diagonalComponentProjection K B χ)
  obtain ⟨y, hy⟩ := Coinvariants.mk_surjective (cocharacterRep D w) a.toAdd.val
  have ht : Coinvariants.mk (cocharacterRep D w) y ∈ Submodule.torsion ℤ A := by
    rw [hy]
    exact a.toAdd.property
  have hval := (cocharacter_torsion D hs hn hζ y).mp ht
  change ofAdd a.toAdd.val = _
  rw [← hy, eq_comm, hf.2.2]
  constructor
  · intro x
    change (tameOrder c (tameConstant K L (χ (ofAdd (Coinvariants.mk (characterRep D w) x))))).toAdd =
      D.datum.toLinearMap (cyclicSum s.val.weightMap degL x) y
    rw [(tame_constant_spec c _).1, toAdd_one, hval]
  · intro x hx
    have hx' := (character_torsion D hs hn x).mpr hx
    have ha : ofAdd (⟨_, ht⟩ : Submodule.torsion ℤ A) = a := toAdd.injective (Subtype.ext hy)
    have ee := he y x ht hx'
    rw [ha, show e a = diagonalComponentProjection K B χ from e.apply_symm_apply _] at ee
    exact (tame_constant_spec c (χ (ofAdd (Coinvariants.mk (characterRep D w) x)))).2.trans ee

variable [IsAlgClosed K]

include hζ hs hn hf in
private theorem cokernel_equiv
    (j : DiagonalComponents K B ≃* Multiplicative (Submodule.torsion ℤ A))
    (hj : ∀ χ, centreToCoinvariants D w j (diagonalComponentProjection K (D.X ⧸ Q D) χ) =
      f (tameCentre D s σ χ)) :
    ∃! e : (Multiplicative A ⧸ (centreToCoinvariants D w j).range) ≃*
        Multiplicative (auxiliaryImage D w),
      ∀ y, e (QuotientGroup.mk (ofAdd (Coinvariants.mk (cocharacterRep D w) y))) =
        ofAdd (auxiliaryProjection D w y) := by
  let F : Multiplicative A →* Multiplicative (auxiliaryImage D w) :=
    (coinvariantMap D w).toAddMonoidHom.rangeRestrict.toMultiplicative
  have hF : Function.Surjective F := by
    intro b
    obtain ⟨a, ha⟩ := b.toAdd.property
    exact ⟨ofAdd a, toAdd.injective (Subtype.ext ha)⟩
  have hker : (centreToCoinvariants D w j).range = F.ker := by
    ext b
    rw [MonoidHom.mem_ker]
    have hb : F b = 1 ↔ coinvariantMap D w b.toAdd = 0 := by
      exact ⟨fun h => congrArg (fun a => a.toAdd.val) h,
        fun h => toAdd.injective (Subtype.ext h)⟩
    rw [hb, tameCentre_image D hζ hs hn hf]
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨χ, rfl⟩ := diagonalComponentProjection_surjective z
      exact ⟨χ, (hj χ).symm⟩
    · rintro ⟨χ, hχ⟩
      exact ⟨_, (hj χ).trans hχ⟩
  let e := (QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective F hF)
  refine ⟨e, fun _ => rfl, ?_⟩
  intro e' he'
  apply MulEquiv.ext
  intro b
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective b
  obtain ⟨y, hy⟩ := Coinvariants.mk_surjective (cocharacterRep D w) a.toAdd
  rw [show a = ofAdd (Coinvariants.mk (cocharacterRep D w) y) from congrArg ofAdd hy.symm]
  exact he' y

end

theorem centreCokernel : CentreCokernelStatement.{u,v,t,r} := by
  intro K L _ _ _ _ _ _ _ c ζ σ hζ hσ D I _ w s hs hn
  let _ : NeZero (Module.finrank (LaurentSeries K) L) := ⟨Module.finrank_pos.ne'⟩
  constructor
  · obtain ⟨eZ, ⟨hZ, hnat⟩, _⟩ := (diagonalComponents K (D.X ⧸ Q D)).2
    let _ : Module.Finite ℤ (characterRep D w).Coinvariants :=
      Module.Finite.of_surjective _ (Coinvariants.mk_surjective (characterRep D w))
    obtain ⟨eT, ⟨hT, _⟩, _⟩ := (diagonalComponents K (characterRep D w).Coinvariants).2
    exact ⟨eZ, eT, hZ, hT, hnat (restrictCentre D w).toAddMonoidHom eT hT⟩
  obtain ⟨e, ⟨he, _⟩, _⟩ := (cyclicCentreImage D w s hs).2.2 _ hn ζ hζ
  obtain ⟨f, hf, _⟩ := existsUnique_tameQuotient D hζ hσ hs hn
  refine ⟨e.symm, ⟨?_, ?_⟩, ?_⟩
  · intro g hg
    exact ⟨tameFixed_class D hζ hs hn hg e he, fun χ =>
      tameFixed_class D hζ hs hn hg e he (χ.comp (restrictCentre D w).toAddMonoidHom.toMultiplicative)⟩
  · apply cokernel_equiv D hζ hs hn hf
    intro χ
    exact tameFixed_class D hζ hs hn hf e he
      (χ.comp (restrictCentre D w).toAddMonoidHom.toMultiplicative)
  · intro j hj
    apply MulEquiv.ext
    intro b
    obtain ⟨χ, rfl⟩ := diagonalComponentProjection_surjective b
    apply toAdd.injective
    apply Subtype.ext
    exact congrArg toAdd (((hj.1 f hf).1 χ).trans (tameFixed_class D hζ hs hn hf e he χ).symm)

end Langlands.Ngo.Local
