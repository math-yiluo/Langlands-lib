import Langlands.Representation.Parahoric.Coefficients.FiniteDimensional
import Langlands.Representation.Parahoric.Coefficients.Level
import Langlands.Representation.Parahoric.Coefficients.Change

/-! # Inflation and change of decomposition on finite-dimensional smooth modules -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Parahoric.Coefficients
open CategoryTheory SmoothRep Compact
universe u v

variable {k : Type v} [Field k] {G H L L' : Type u} [Group G] [Group H] [Group L] [Group L']
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace L] [TopologicalSpace L']

/-- Pullback leaves the underlying finite-dimensional vector space unchanged. -/
def fdPull (q : G →* H) (hq : Continuous q) : FD k H ⥤ FD k G :=
  (finiteProperty k G).lift ((finiteProperty k H).ι ⋙ pull q hq) fun X => X.property

theorem fdPull_obj (q : G →* H) (hq : Continuous q) (N : FD k H) :
    ((fdPull q hq).obj N).obj = (pull q hq).obj N.obj := rfl

theorem fdPull_map (q : G →* H) (hq : Continuous q) {N N' : FD k H} (f : N ⟶ N') :
    ((fdPull q hq).map f).hom = (pull q hq).map f.hom := rfl

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
  {ι : L →* G} {ι' : L' →* H}

section Inflation
variable {D : Pair ι} {E : Pair ι'} (F : D.Hom E)
  (hG : InvertibleProOrder k G) (hH : InvertibleProOrder k H)

/-- Restriction commutes with inflation on finite-dimensional modules. -/
def fdResInfl : fdPull F.q F.cont ⋙ fdRes D hG ≅ fdRes E hH ⋙ fdPull F.qL F.contL :=
  NatIso.ofComponents (fun N => ObjectProperty.isoMk (finiteProperty k L)
    ((resInfl F hG hH).app N.obj)) (by
      intro X Y f
      apply (finiteProperty k L).ι.map_injective
      exact (resInfl F hG hH).hom.naturality f.hom)

theorem fdResInfl_hom (N : FD k H) :
    ((fdResInfl F hG hH).hom.app N).hom = (resInfl F hG hH).hom.app N.obj := rfl

variable [IsTopologicalGroup L] [CompactSpace L] [T2Space L] [TotallyDisconnectedSpace L]
  [IsTopologicalGroup L'] [CompactSpace L'] [T2Space L'] [TotallyDisconnectedSpace L']
  (hL : InvertibleProOrder k L) (hL' : InvertibleProOrder k L')
  (hq : Function.Surjective F.q) (hD : D.IsProduct) (hE : E.IsProduct)

/-- Induction commutes with inflation on finite-dimensional modules. -/
def fdIndInfl : fdPull F.qL F.contL ⋙ fdInd D hG hL hD ≅ fdInd E hH hL' hE ⋙ fdPull F.q F.cont :=
  NatIso.ofComponents (fun M => ObjectProperty.isoMk (finiteProperty k G)
    ((indInfl F hG hH hq hD hE).app M.obj)) (by
      intro X Y f
      apply (finiteProperty k G).ι.map_injective
      exact (indInfl F hG hH hq hD hE).hom.naturality f.hom)

theorem fdIndInfl_hom (M : FD k L') :
    ((fdIndInfl F hG hH hL hL' hq hD hE).hom.app M).hom = (indInfl F hG hH hq hD hE).hom.app M.obj :=
  rfl

end Inflation

section Change
variable (D E : Pair ι) (hG : InvertibleProOrder k G)

/-- Change of restriction on finite-dimensional modules. -/
def fdChangeRes (hD : D.IsProduct) (hE : E.IsProduct) (h : D.Compatible E) :
    fdRes D hG ≅ fdRes E hG :=
  NatIso.ofComponents (fun N => ObjectProperty.isoMk (finiteProperty k L)
    ((changeRes D E hG hD hE h).app N.obj)) (by
      intro X Y f
      apply (finiteProperty k L).ι.map_injective
      exact (changeRes D E hG hD hE h).hom.naturality f.hom)

theorem fdChangeRes_hom (hD : D.IsProduct) (hE : E.IsProduct) (h : D.Compatible E) (N : FD k G) :
    ((fdChangeRes D E hG hD hE h).hom.app N).hom = (changeRes D E hG hD hE h).hom.app N.obj := rfl

variable [IsTopologicalGroup L] [CompactSpace L] [T2Space L] [TotallyDisconnectedSpace L]
  (hL : InvertibleProOrder k L)

/-- Change of induction on finite-dimensional modules. -/
def fdChangeInd (hD : D.IsProduct) (hE : E.IsProduct) (h : D.Compatible E) :
    fdInd D hG hL hD ≅ fdInd E hG hL hE :=
  NatIso.ofComponents (fun M => ObjectProperty.isoMk (finiteProperty k G)
    ((changeInd D E hG hL hD hE h).app M.obj)) (by
      intro X Y f
      apply (finiteProperty k G).ι.map_injective
      exact (changeInd D E hG hL hD hE h).hom.naturality f.hom)

theorem fdChangeInd_hom (hD : D.IsProduct) (hE : E.IsProduct) (h : D.Compatible E) (M : FD k L) :
    ((fdChangeInd D E hG hL hD hE h).hom.app M).hom = (changeInd D E hG hL hD hE h).hom.app M.obj :=
  rfl

end Change

section Level
variable {I : Iwahori G} (P : I.Level) (hG : InvertibleProOrder k G)

local instance leviCompact (J : Iwahori G) : CompactSpace J.L :=
  isCompact_iff_compactSpace.mp J.isClosed_L.isCompact

/-- Inflation of restriction at any compatible level. -/
def fdResLevel : fdPull P.hom.q P.hom.cont ⋙ fdRes I.pair hG ≅
    fdRes P.pair (hG.quotient P.K) ⋙ fdPull P.hom.qL P.hom.contL :=
  fdResInfl P.hom hG (hG.quotient P.K)

/-- Inflation of induction at any compatible level. -/
def fdIndLevel : fdPull P.hom.qL P.hom.contL ⋙ fdInd I.pair hG (hG.subgroup I.L) I.isProduct ≅
    fdInd P.pair (hG.quotient P.K) ((hG.quotient P.K).subgroup P.levi) P.isProduct ⋙
      fdPull P.hom.q P.hom.cont :=
  fdIndInfl P.hom hG (hG.quotient P.K) (hG.subgroup I.L) ((hG.quotient P.K).subgroup P.levi)
    P.surjective I.isProduct P.isProduct

/-- Descent of a finite-dimensional smooth representation of the ambient group. -/
def fdDescendG (N : FD k G) (hN : ∀ g ∈ P.K, ∀ n : N.obj, N.obj.representation g n = n) :
    FD k (G ⧸ P.K) := ⟨descendG P N.obj hN, N.property⟩

/-- Descent of a finite-dimensional smooth representation of the Levi. -/
def fdDescendL (M : FD k I.L)
    (hM : ∀ l : I.L, l.val ∈ P.K → ∀ m : M.obj, M.obj.representation l m = m) :
    FD k P.levi := ⟨descendL P M.obj hM, M.property⟩

/-- Finite-dimensional restriction computed in the quotient. -/
def fdResOfLevel (N : FD k G) (hN : ∀ g ∈ P.K, ∀ n : N.obj, N.obj.representation g n = n) :
    (fdRes I.pair hG).obj N ≅ (fdPull P.hom.qL P.hom.contL).obj
      ((fdRes P.pair (hG.quotient P.K)).obj (fdDescendG P N hN)) :=
  ObjectProperty.isoMk (finiteProperty k I.L) (resOfLevel P hG N.obj hN)

/-- Finite-dimensional induction computed in the quotient. -/
def fdIndOfLevel (M : FD k I.L)
    (hM : ∀ l : I.L, l.val ∈ P.K → ∀ m : M.obj, M.obj.representation l m = m) :
    (fdInd I.pair hG (hG.subgroup I.L) I.isProduct).obj M ≅ (fdPull P.hom.q P.hom.cont).obj
      ((fdInd P.pair (hG.quotient P.K) ((hG.quotient P.K).subgroup P.levi) P.isProduct).obj
        (fdDescendL P M hM)) :=
  ObjectProperty.isoMk (finiteProperty k G) (indOfLevel P hG M.obj hM)

theorem fdResOfLevel_hom (N : FD k G) (hN : ∀ g ∈ P.K, ∀ n : N.obj, N.obj.representation g n = n) :
    (fdResOfLevel P hG N hN).hom.hom = (resOfLevel P hG N.obj hN).hom := rfl

theorem fdIndOfLevel_hom (M : FD k I.L)
    (hM : ∀ l : I.L, l.val ∈ P.K → ∀ m : M.obj, M.obj.representation l m = m) :
    (fdIndOfLevel P hG M hM).hom.hom = (indOfLevel P hG M.obj hM).hom := rfl

/-- Every finite-dimensional input admits such a computation at a basis level. -/
theorem exists_fdResOfLevel (I : Iwahori G) (N : FD k G) :
    ∃ (i : ℕ) (hN : ∀ g ∈ I.K i, ∀ n : N.obj, N.obj.representation g n = n),
      let Q := I.level i
      Nonempty ((fdRes I.pair hG).obj N ≅ (fdPull Q.hom.qL Q.hom.contL).obj
        ((fdRes Q.pair (hG.quotient Q.K)).obj (fdDescendG Q N hN))) := by
  let : FiniteDimensional k N.obj := N.property
  obtain ⟨i, hi⟩ := exists_level_trivialG I N.obj
  exact ⟨i, hi, ⟨fdResOfLevel (I.level i) hG N hi⟩⟩

/-- Every finite-dimensional Levi input admits induction at a basis level. -/
theorem exists_fdIndOfLevel (I : Iwahori G) (M : FD k I.L) :
    ∃ (i : ℕ) (hM : ∀ l : I.L, l.val ∈ I.K i → ∀ m : M.obj, M.obj.representation l m = m),
      let Q := I.level i
      Nonempty ((fdInd I.pair hG (hG.subgroup I.L) I.isProduct).obj M ≅
        (fdPull Q.hom.q Q.hom.cont).obj
          ((fdInd Q.pair (hG.quotient Q.K) ((hG.quotient Q.K).subgroup Q.levi) Q.isProduct).obj
            (fdDescendL Q M hM))) := by
  let : FiniteDimensional k M.obj := M.property
  obtain ⟨i, hi⟩ := exists_level_trivialL I M.obj
  exact ⟨i, hi, ⟨fdIndOfLevel (I.level i) hG M hi⟩⟩

end Level

end Langlands.Parahoric.Coefficients
