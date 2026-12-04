import Langlands.Automorphic.ConstantRealizationProperties
import Langlands.Automorphic.LocalArithmeticTransport
import Langlands.Automorphic.Unramified.IsobaricFiniteLocalConstituents
import Langlands.Automorphic.Unramified.PrimeCyclicBaseChangeTower

/-! # Arithmetic pullback of local constituent multiset equality -/

noncomputable section

set_option autoImplicit false

universe uK uL uF

namespace Langlands.Automorphic

open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicGLTransport

local instance constituentTransportRationalGroup {K : Type*} [Field K] [NumberField K]
    (n : ℕ) : AddCommGroup (RationalInvariantFunctions K n) := Submodule.addCommGroup _
local instance constituentTransportContinuousGroup {K : Type*} [Field K] [NumberField K]
    (n : ℕ) : AddCommGroup (ContinuousRationalFunctions K n) := Submodule.addCommGroup _
local instance constituentTransportSmoothGroup {K : Type*} [Field K] [NumberField K]
    (n : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions K n) := Submodule.addCommGroup _
local instance constituentTransportFormsGroup {K : Type*} [Field K] [NumberField K]
    (n : ℕ) : AddCommGroup (AutomorphicForms K n) := Submodule.addCommGroup _
local instance constituentTransportLocalGroup {K : Type*} [Field K] [NumberField K]
    {n : ℕ} {v : FinitePlace K} (A : LocalRealization K n v) :
    AddCommGroup A.Space := Submodule.addCommGroup _

variable {K : Type uK} {L : Type uL}
  [Field K] [NumberField K] [Field L] [NumberField L]
  [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)]
  {r : ℕ}

private def pullbackEquiv {G H V W : Type*} [Group G] [Group H]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ H V} {σ : Representation ℂ H W} (a : G →* H)
    (e : ρ.Equiv σ) : Representation.Equiv (ρ.comp a) (σ.comp a) :=
  Representation.Equiv.mk e.toLinearEquiv fun g => e.isIntertwining' (a g)

set_option maxHeartbeats 4500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem finiteLocalClass_eq_of_arithmeticTransport
    (e : K ≃+* L) (v : FinitePlace K)
    {S T : CuspidalOperatorRealization L r}
    {S' T' : CuspidalOperatorRealization K r}
    (hS : S.IsArithmeticTransport e.symm S') (hT : T.IsArithmeticTransport e.symm T')
    (P : CuspidalSpectralPresentation.{uL, uL} S)
    (Q : CuspidalSpectralPresentation.{uL, uL} T)
    (P' : CuspidalSpectralPresentation.{uK, uK} S')
    (Q' : CuspidalSpectralPresentation.{uK, uK} T')
    (hP : (P.localComponent (finitePlaceEquiv e.symm v)).IsIrreducible)
    (hQ : (Q.localComponent (finitePlaceEquiv e.symm v)).IsIrreducible)
    (hP' : (P'.localComponent v).IsIrreducible)
    (hQ' : (Q'.localComponent v).IsIrreducible)
    (h : S.isoClass.finiteLocalClass (finitePlaceEquiv e.symm v) =
      T.isoClass.finiteLocalClass (finitePlaceEquiv e.symm v)) :
    S'.isoClass.finiteLocalClass v = T'.isoClass.finiteLocalClass v := by
  let a := localEquiv (r + 1) e.symm v
  have ha (g : FiniteLocalGL L (r + 1) (finitePlaceEquiv e.symm v)) :
      finiteEquiv (r + 1) e.symm
        (FiniteAdelicGL.localInclusion L (r + 1) (finitePlaceEquiv e.symm v) g) =
      FiniteAdelicGL.localInclusion K (r + 1) v (a g) :=
    finiteEquiv_localInclusion (r + 1) e.symm v g
  obtain ⟨p⟩ := P.nonempty_localComponent_equiv_of_arithmeticTransport
    (S := S) (T := S') P' (finitePlaceEquiv e.symm v) v e.symm a.toMulEquiv ha hS hP hP'
  obtain ⟨q⟩ := Q.nonempty_localComponent_equiv_of_arithmeticTransport
    (S := T) (T := T') Q' (finitePlaceEquiv e.symm v) v e.symm a.toMulEquiv ha hT hQ hQ'
  have hp := CuspidalOperatorRealization.finiteLocalClass_isoClass S P
    (finitePlaceEquiv e.symm v) hP
  have hq := CuspidalOperatorRealization.finiteLocalClass_isoClass T Q
    (finitePlaceEquiv e.symm v) hQ
  obtain ⟨f⟩ := ((P.localComponent _).isoClass_eq_iff (Q.localComponent (finitePlaceEquiv e.symm v))).mp
    (hp.symm.trans (h.trans hq))
  let g := p.symm.trans ((pullbackEquiv a.symm.toMonoidHom f).trans q)
  have hc := ((P'.localComponent v).isoClass_eq_iff (Q'.localComponent v)).mpr ⟨g⟩
  exact (CuspidalOperatorRealization.finiteLocalClass_isoClass S' P' v hP').trans
    (hc.trans (CuspidalOperatorRealization.finiteLocalClass_isoClass T' Q' v hQ').symm)

private theorem exists_irreducible_presentation {F : Type uF}
    [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    (S : CuspidalOperatorRealization F r) :
    ∃ P : CuspidalSpectralPresentation.{uF, uF} S,
      ∀ v, (P.localComponent v).IsIrreducible := by
  obtain ⟨A, hI, hA⟩ := cuspidalIrreducibleAdmissibleFiniteSliceExistence F r S
  obtain ⟨P, hP⟩ := S.exists_presentation_of_finiteSlice A hI hA
  exact ⟨P, fun v => (hP v).1⟩

private theorem finiteLocalClass_comap_congr
    (e : K ≃+* L) (v : FinitePlace K) (c d : CuspidalOperatorRealization.IsoClass L r)
    (h : c.finiteLocalClass (finitePlaceEquiv e.symm v) =
      d.finiteLocalClass (finitePlaceEquiv e.symm v)) :
    (c.arithmeticComap e).finiteLocalClass v = (d.arithmeticComap e).finiteLocalClass v := by
  obtain ⟨S, rfl⟩ := c.exists_representative
  obtain ⟨T, rfl⟩ := d.exists_representative
  obtain ⟨P, hP⟩ := exists_irreducible_presentation S
  obtain ⟨Q, hQ⟩ := exists_irreducible_presentation T
  obtain ⟨P', hP'⟩ := exists_irreducible_presentation (S.arithmeticComap e)
  obtain ⟨Q', hQ'⟩ := exists_irreducible_presentation (T.arithmeticComap e)
  have hS : S.IsArithmeticTransport e.symm (S.arithmeticComap e) :=
    OperatorRealization.IsArithmeticTransport.symm (S.isArithmeticTransport_arithmeticComap e)
  have hT : T.IsArithmeticTransport e.symm (T.arithmeticComap e) :=
    OperatorRealization.IsArithmeticTransport.symm (T.isArithmeticTransport_arithmeticComap e)
  exact finiteLocalClass_eq_of_arithmeticTransport e v hS hT P Q P' Q'
    (hP _) (hQ _) (hP' v) (hQ' v) h

/-- Local multiset equality survives arithmetic pullback of the global data
and pullback of the place. -/
theorem IsobaricData.localConstituentsAt_eq_arithmeticComap
    (e : K ≃+* L) (v : FinitePlace K) {D D' : IsobaricData L}
    (h : D.localConstituentsAt (finitePlaceEquiv e.symm v) =
      D'.localConstituentsAt (finitePlaceEquiv e.symm v)) :
    (D.arithmeticComap e).localConstituentsAt v = (D'.arithmeticComap e).localConstituentsAt v := by
  let w := finitePlaceEquiv e.symm v
  let f (c : PositiveRankCuspidalClass L) : FiniteLocalConstituentClass w :=
    ⟨c.1, c.2.finiteLocalClass w⟩
  let g (c : PositiveRankCuspidalClass L) : FiniteLocalConstituentClass v :=
    ⟨c.1, (c.2.arithmeticComap e).finiteLocalClass v⟩
  have hf : g.FactorsThrough f := by
    rintro ⟨s, c⟩ ⟨t, d⟩ hcd
    have hr : s = t := congrArg Sigma.fst hcd
    subst t
    have hcd' : c.finiteLocalClass w = d.finiteLocalClass w :=
      eq_of_heq (Sigma.mk.inj_iff.mp hcd).2
    exact congrArg (Sigma.mk s) (finiteLocalClass_comap_congr e v c d hcd')
  let : Nonempty (FiniteLocalConstituentClass v) :=
    ⟨⟨0, (ConstantFunctions.rankOneCuspidalClass K).finiteLocalClass v⟩⟩
  obtain ⟨t, ht⟩ := (Function.factorsThrough_iff g).mp hf
  change D.map f = D'.map f at h
  simp only [IsobaricData.arithmeticComap, IsobaricData.localConstituentsAt, Multiset.map_map]
  change D.map g = D'.map g
  rw [ht, ← Multiset.map_map, ← Multiset.map_map, h]

end Langlands.Automorphic
