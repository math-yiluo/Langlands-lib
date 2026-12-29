import Langlands.Stabilization.Geometric.CoefficientRankRestriction

/-! # Identity intervals on a bounded subsystem -/

noncomputable section
open Filter Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

universe u v w r

namespace Langlands.Stabilization.Geometric

open CoefficientCase PlaceProjection

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {S : Finset (Place F)} {A : CoefficientCase.{u,v,w,r} F}
    {M : CoefficientSystem.{u,v,w,r} F} {X : M.Resolved} {n : ℕ}

/-- Product data for recovering the stable tensor law using only
normalizations at the two levels of the same group. -/
structure CoefficientCase.Enlargement.TensorData (Y : A.Enlargement S) : Prop where
  ordinary : Y.OrdinaryProducts
  independent : LinearIndependent ℂ Y.P.orbital
  regular : A.G.toMultipleGroup.IsQuasiSplit → Nonempty Y.RegularProducts

namespace CoefficientSystem.Resolved

theorem RawFamilies.tensorData (P : X.RawFamilies) (ha : A ∈ X.cases)
    (hc : ConjugacyMeasureStatement.{u}) {Y : A.Enlargement S}
    (ht : finiteHecke A.ζ (S \ A.V) ≤ Y.P.tests)
    (hm : ∀ k, MeasuredClass k ((Y.P.orbital k).comp (Submodule.inclusion ht)))
    (hp : ∀ δ l, Y.TensorPart δ.1 (Y.I.productE δ l).1)
    (hg : A.G.toMultipleGroup.IsQuasiSplit → A.Z.HeightMaps (S \ A.V))
    (hn : A.G.toMultipleGroup.IsQuasiSplit →
      ∀ δ (k : ↥(A.Z.semisimpleFactors (S \ A.V))), k.val ∉ A.Z.unramifiedClasses A.V S →
        PlaceProjection.Regular.Normalization Y δ k) : Y.TensorData := by
  have hi := (P.source ha).independent hc (fun v => (Finset.mem_sdiff.mp v.property).2)
    Y.P.stabilizer ht Y.P.orbital hm
  exact ⟨Enlargement.ordinaryProducts_of_tensorParts hi hp,hi,
    fun h => ⟨Y.regularProductsOfMeasures hc (hg h) fun δ k hk => (hn h δ k hk).measures hc⟩⟩

theorem IdentityBasis.throughRank {Y : A.Enlargement S} (B : X.IdentityBasis Y)
    (T : Y.TensorData) (h : A.G.inductionRank ≤ n) : (X.throughRank n).IdentityBasis Y where
  member := X.mem_throughRank.mpr ⟨B.member,h⟩
  identity := B.identity
  laws := B.laws
  tensor R ha ht hq := (T.regular hq).some.stableTensor (R.normalization ha hq)
    (R.normalization (X.mem_throughRank.mpr ⟨B.member,h⟩) hq) T.ordinary T.independent ht

omit [DecidableEq (Place F)] in
theorem LeviData.rank_le (L : X.LeviData A) (h : A.G.inductionRank ≤ n) (i : L.L.Index) :
    (L.L.levi i).M.G.inductionRank ≤ n :=
  le_trans (Descent.InductionStep.rank_lt (.inl (L.L.levi i).proper)).le h

def LeviData.throughRank (L : X.LeviData A) (h : A.G.inductionRank ≤ n) :
    (X.throughRank n).LeviData A :=
  { L with member := fun i => X.mem_throughRank.mpr ⟨L.member i,L.rank_le h i⟩ }

omit [DecidableEq (Place F)] in
theorem AtIdentity.of_throughRank {p : A.ζ.Part A.V}
    (a : (X.throughRank n).AtIdentity S A p) : X.AtIdentity S A p :=
  ⟨(X.mem_throughRank.mp a.member).1,a.places,a.identity⟩

namespace RawFamilies

open IdentityFamily

variable {P : X.RawFamilies} {hl : UnipotentRawLiftsStatement.{u,v,w,r,u}}
    {hr : UnipotentRestrictionStatement.{u,v,w,r,u,u}}

def Original.throughRank (O : P.Original hl A) (h : A.G.inductionRank ≤ n) :
    (P.throughRank n).Original hl A where
  L := O.L.throughRank h
  order := O.order
  radical := O.radical

variable {ha : A ∈ X.cases} {O : P.Original hl A}

def IdentityInterval.throughRank (D : P.IdentityInterval hl unipotentFactorization hr ha O S)
    (h : A.G.inductionRank ≤ n) (t : D.Y.full.TensorData) (s : ∀ i, (D.Y.sub i).TensorData) :
    (P.throughRank n).IdentityInterval hl unipotentFactorization hr
      (X.mem_throughRank.mpr ⟨ha,h⟩) (O.throughRank h) S where
  Y := D.Y
  full := D.full.throughRank t h
  sub i := (D.sub i).throughRank (s i) (O.L.rank_le h i)
  s := D.s
  integrals := D.integrals
  ambient := D.ambient
  levi := D.levi
  sections := D.sections
  splitting := D.splitting

variable (P hl hr)

/-- Choose intervals with tensor data on the ambient group and each
proper Levi. The exceptional places may depend on the original case. -/
structure RegularIntervals where
  toral : ∀ {B a}, X.AtIdentity (archSet F) B a → ∀ e, (B.C.proper.aux e).ToralImages
  original : ∀ {B a}, X.AtIdentity (archSet F) B a → P.Original hl B
  levels : ∀ {B} (hb : B ∈ X.cases), B.V = archSet F → B.G.LevelProduct (P.K hb)
  finite : ∀ {B a} (b : X.AtIdentity (archSet F) B a) i,
    ((original b).L.L.levi i).M.G.FiniteLocalUnipotent
  intervals : ∀ {B a} (b : X.AtIdentity (archSet F) B a), ∀ᶠ q : FinitePlace F in cofinite,
    P.IntegralAt b.member (insert (Sum.inr q) (archSet F)) →
    (∀ i, P.IntegralAt ((original b).L.member i) (insert (Sum.inr q) (archSet F))) →
    ∃ D : P.IdentityInterval hl unipotentFactorization hr b.member (original b)
      (insert (Sum.inr q) (archSet F)), D.Y.full.TensorData ∧ ∀ i, (D.Y.sub i).TensorData

variable {P hl hr}

def RegularIntervals.throughRank (I : P.RegularIntervals hl hr) (n : ℕ) :
    (P.throughRank n).ArchimedeanIntervals hl hr where
  toral b := I.toral b.of_throughRank
  original b := (I.original b.of_throughRank).throughRank (X.mem_throughRank.mp b.member).2
  levels hb := I.levels (X.mem_throughRank.mp hb).1
  finite b := I.finite b.of_throughRank
  intervals b := by
    filter_upwards [I.intervals b.of_throughRank] with q hq
    intro h k
    obtain ⟨D,t,s⟩ := hq h k
    exact ⟨D.throughRank (X.mem_throughRank.mp b.member).2 t s⟩

end RawFamilies
end CoefficientSystem.Resolved
end Langlands.Stabilization.Geometric
