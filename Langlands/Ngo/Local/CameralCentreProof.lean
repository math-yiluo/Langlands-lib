import Langlands.Ngo.Local.CameralCentre
import Langlands.Ngo.Local.CameralQuotientProof
import Langlands.Ngo.Local.WeilCentreProof

/-! # Canonical torsion classes on the cameral cover -/

noncomputable section

namespace Langlands.Ngo.Local

open scoped TensorProduct
open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open GroupScheme CommutativeAlgebra.NormalizedCover Langlands.LocalField.TameLaurent
open Multiplicative Representation

universe u v t r

section

variable {K : Type u} {L : Type r} [Field K] [Field L]
  [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
  [IsScalarTower (PowerSeries K) (LaurentSeries K) L]
  [FiniteDimensional (LaurentSeries K) L] {c d : Coordinates K L}
  {ζ η : Kˣ} {I : Type t} [Group I] {θ : I →* (L ≃ₐ[LaurentSeries K] L)}
  {g i : I}

local notation "degL" => Module.finrank (LaurentSeries K) L

private theorem weyl_generator {W : Type v} [Group W] {π : I →* W}
    (hπ : ∀ i j, θ i = θ j → π i = π j)
    (hg : IsGenerator c ζ (θ g)) :
    Subgroup.zpowers (π g) = π.range ∧ π g ^ degL = 1 := by
  constructor
  · refine le_antisymm (Subgroup.zpowers_le.mpr ⟨g, rfl⟩) ?_
    rintro _ ⟨j, rfl⟩
    obtain ⟨a, ha⟩ := hg.2.1 (θ j)
    rw [hπ j (g ^ a) (by rw [map_pow, ha]), map_pow]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
  · have hθ : θ (g ^ degL) = θ 1 := by
      rw [map_pow, map_one, ← hg.1, pow_orderOf_eq_one]
    rw [← map_pow, hπ _ _ hθ, map_one]

private theorem torsion_change [IsAlgClosed K] (D : BasedDatum.{v,u,u})
    {π : I →* D.datum.weylGroup} (hπ : ∀ i j, θ i = θ j → π i = π j)
    (hζ : IsPrimitiveRoot (ζ : K) degL) (hg : IsGenerator c ζ (θ g))
    (hη : IsPrimitiveRoot (η : K) degL) (hi : IsGenerator d η (θ i))
    {j : CentreTorsionEquiv D π K} (hj : IsCentreTorsion D π (π g) degL ζ j) :
    IsCentreTorsion D π (π i) degL η j := by
  obtain ⟨hsg, hng⟩ := weyl_generator hπ hg
  obtain ⟨hsi, hni⟩ := weyl_generator hπ hi
  have hfac (u v : I) (h : θ u = θ v) : characterRep D π u = characterRep D π v := by
    change (π u).val.weightMap = (π v).val.weightMap
    rw [hπ u v h]
  apply ((centreEquivariance.{v,0,u,t,0,r} D π (π i) hsi η).2.1 d (θ i) hη hi hni j).mpr
  intro f hf χ
  obtain ⟨F, hF, _⟩ := existsUnique_tameQuotient D hζ hg hsg hng
  have hval := tameFixed_class D hζ hsg hng hF j.symm hj χ
  obtain ⟨y, hy⟩ := Coinvariants.mk_surjective (cocharacterRep D π)
    (j (diagonalComponentProjection K _ χ)).toAdd.val
  rw [← hy, eq_comm, hf.2.2]
  have hp := (hF.2.2 (tameFixed D π (π g) hsg (θ g) χ) y).mp
    (hval.symm.trans (congrArg ofAdd hy.symm))
  exact tameRepresents_change hfac hζ hg hη hi hp

private theorem unique_torsion [IsAlgClosed K] (D : BasedDatum.{v,u,u})
    {π : I →* D.datum.weylGroup} (hπ : ∀ i j, θ i = θ j → π i = π j)
    (hζ : IsPrimitiveRoot (ζ : K) degL) (hg : IsGenerator c ζ (θ g))
    (j : CentreTorsionEquiv D π K) (hj : IsCentreTorsion D π (π g) degL ζ j)
    {P : CentreTorsionEquiv D π K → Prop} (hP : P j) :
    ∃! e : CentreTorsionEquiv D π K,
      (∀ (d : Coordinates K L) (η : Kˣ) (i : I),
        IsPrimitiveRoot (η : K) degL → IsGenerator d η (θ i) →
          IsCentreTorsion D π (π i) degL η e) ∧ P e := by
  obtain ⟨hsg, hng⟩ := weyl_generator hπ hg
  have _ : NeZero degL := ⟨Module.finrank_pos.ne'⟩
  refine ⟨j, ⟨fun _ _ _ hη hi => torsion_change D hπ hζ hg hη hi hj, hP⟩, ?_⟩
  intro e he
  exact (existsUnique_centreTorsion D hsg hng hζ).unique (he.1 c ζ g hζ hg) hj

private theorem genericBranch_right {R F C : Type u} [CommRing R] [Field F] [Algebra R F]
    [CommRing C] [Algebra R C] [Module.Finite R C] {E : Type r} [Field E]
    [Algebra F E] [Algebra R E] [IsScalarTower R F E]
    (r : algebra R F C →ₐ[R] integralClosure R E) (z : C) :
    (r (pullback R F C z) : E) = genericBranch r (Algebra.TensorProduct.includeRight z) := by
  exact ((genericBranch_tmul r 1 z).trans (by rw [map_one, one_mul])).symm

end

set_option maxHeartbeats 550000 in
theorem cameralCentre_of_formula {K : Type u} {L : Type r} [Field K] [Field L]
    [IsAlgClosed K] [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
    [IsScalarTower (PowerSeries K) (LaurentSeries K) L] [FiniteDimensional (LaurentSeries K) L]
    (D : BasedDatum.{v,u,u}) {I : Type t} [Group I]
    (θ : I →* (L ≃ₐ[LaurentSeries K] L)) (π : I →* D.datum.weylGroup)
    (hπ : ∀ i j, θ i = θ j → π i = π j)
    (hgen : ∃ (c : Coordinates K L) (ζ : Kˣ) (g : I),
      IsPrimitiveRoot (ζ : K) (Module.finrank (LaurentSeries K) L) ∧ IsGenerator c ζ (θ g))
    {C : Type u} [CommRing C] [Algebra (PowerSeries K) C]
    (ρ : D.datum.weylGroup →* (C →ₐ[PowerSeries K] C))
    (y : LaurentSeries K ⊗[PowerSeries K] C →ₐ[LaurentSeries K] L)
    (b : C →ₐ[PowerSeries K] integralClosure (PowerSeries K) L) :
    letI := discResidue K
    ∀ (s : integralClosure (PowerSeries K) L →ₐ[PowerSeries K] K),
    (∀ z, (b z : L) = y (Algebra.TensorProduct.includeRight z)) →
    ∀ hb : ∀ w ∈ π.range, ∀ z, s (b (ρ w z)) = s (b z),
    (∃ f : FixedWeil.points ρ (characterAction D.datum)
        (CommAlgCat.of (CommRingCat.of (PowerSeries K)) (LaurentSeries K)) →*
        Multiplicative (cocharacterRep D π).Coinvariants,
      Function.Surjective f ∧ ∀ (d : Coordinates K L) (η : Kˣ) (i : I),
        IsPrimitiveRoot (η : K) (Module.finrank (LaurentSeries K) L) → IsGenerator d η (θ i) →
        ∀ p m, f p = ofAdd (Coinvariants.mk (cocharacterRep D π) m) ↔
          tameRepresents d η (characterRep D π i) (weilGenericEval ρ (characterAction D.datum) y p)
            (D.datum.flip.toPerfPair m)) →
    CameralCentreFormula D θ π ρ y b s hb := by
  intro s hy hb hq
  unfold CameralCentreFormula
  intro τ α β O F res red ev Z sp n Formula
  obtain ⟨c, ζ, g, hζ, hg⟩ := hgen
  obtain ⟨hsg, hng⟩ := weyl_generator hπ hg
  obtain ⟨f, hf, hfml⟩ := hq
  have hu : ∀ f', Formula f' → f' = f := by
    intro f' hf'
    apply MonoidHom.ext
    intro p
    have hm0 := Coinvariants.mk_surjective β (f p).toAdd
    let m := hm0.choose
    have hm := hm0.choose_spec
    exact ((hf' c ζ g hζ hg p m).mpr
      ((hfml c ζ g hζ hg p m).mp (congrArg ofAdd hm.symm))).trans (congrArg ofAdd hm)
  refine ⟨⟨f, hfml, hu⟩, ?_⟩
  have hweil :=
    (weilCentreComparison D).2 c ζ (θ g) hζ hg π (π g) hsg hng ρ y b s hy hb
  let j := hweil.exists.choose
  have hj := hweil.exists.choose_spec.1
  have hv := hweil.exists.choose_spec.2.1
  have hc := hweil.exists.choose_spec.2.2.2
  refine unique_torsion (K := K) (L := L) (I := I)
    (θ := θ) (π := π) (c := c) (ζ := ζ) (g := g) D hπ hζ hg j hj ?_
  · intro f' hf'
    have heq := hu f' hf'
    subst f'
    have hval (q : FixedWeil.points ρ τ O) :
        f (res q) = ofAdd (j (diagonalComponentProjection K α.Coinvariants (ev (red q)))).toAdd.val := by
      have hm0 := Coinvariants.mk_surjective β
        (j (diagonalComponentProjection K α.Coinvariants (ev (red q)))).toAdd.val
      let m := hm0.choose
      have hm := hm0.choose_spec
      exact ((hfml c ζ g hζ hg (res q) m).mpr ((hv q m).mpr hm)).trans (congrArg ofAdd hm)
    refine ⟨hf, hval, ?_, hc f (hfml c ζ g hζ hg)⟩
    intro q
    rw [hval q]
    constructor
    · intro he
      apply j.injective
      rw [map_one]
      exact toAdd.injective (Subtype.ext (congrArg toAdd he))
    · intro he
      rw [he, map_one]
      rfl

set_option maxHeartbeats 550000 in
theorem cameralCentre : CameralCentreStatement.{u,v} := by
  intro K _ _ D hgood a _ _ hrank hn x h π
  have := (weylOrderUnit K D.I D.X D.Y D.datum D.base hgood).1
  have hsplit := cameralSplitting (K := K) (P := D.datum) D.base hgood x h
  have hfd : FiniteDimensional (LaurentSeries K) (monodromyField π) := hsplit.choose
  have hgal : IsGalois (LaurentSeries K) (monodromyField π) := hsplit.choose_spec.choose
  have hinfo := hsplit.choose_spec.choose_spec
  intro r s hr hs y ρ b hb
  have hbr := hinfo.2.2 a r hr hn
  have hπ (i j : Inertia K) (hij : branchGalois π i = branchGalois π j) : π i = π j := by
    refine @hbr.2.1 (π i) (π j) ?_
    apply AlgHom.ext
    intro z
    exact (hbr.2.2 i z).symm.trans ((DFunLike.congr_fun hij (y z)).trans (hbr.2.2 j z))
  have hquot := cameralQuotient D hgood a hrank hn x h r s hr hs
  have hq := hquot.choose_spec.choose_spec
  let f := hq.exists.choose
  have hf := hq.exists.choose_spec
  have hy : ∀ z, (b z : monodromyField π) = y (Algebra.TensorProduct.includeRight z) :=
    genericBranch_right (C := cameralAlgebra a) (F := LaurentSeries K) (E := monodromyField π) r
  have result := cameralCentre_of_formula (K := K) (L := monodromyField π) (C := cameralAlgebra a)
    (I := Inertia K) D (branchGalois π) π hπ hinfo.2.1 ρ y b s hy hb ⟨f, hf.1, hf.2.1⟩
  exact ⟨hfd, hgal, result⟩

end Langlands.Ngo.Local
