import Langlands.BaseChange.Unitary.SimilitudeClosedStandardLevi
import Langlands.BaseChange.ElementaryFunction
import Langlands.BaseChange.Unitary.KottwitzLevelTopology
import Langlands.BaseChange.Unitary.SimilitudeRegularFundamentalLemma
import Langlands.Representation.Jacquet.IwahoriContraction

/-! # Regular elementary matching for unramified unitary similitudes -/

noncomputable section

set_option autoImplicit false

open Langlands.HarmonicAnalysis (SchwartzBruhat)
open Langlands.Shimura (CompactOpenLevel)
open Topology

namespace Langlands.BaseChange.Unitary

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- The upper unipotent radical for the given standard blocks. -/
def standardRadical (P : StandardLeviShape C.unitary) : Subgroup C.G :=
  (Subgroup.pi Set.univ (fun w => (P.blocks w).unipotentSubgroup (C.unitary.B w))).comap
    (MulEquiv.piUnits.toMonoidHom.comp C.matrixUnit)

/-- The opposite unipotent radical for the same blocks. -/
def standardOppositeRadical (P : StandardLeviShape C.unitary) : Subgroup C.G :=
  (Subgroup.pi Set.univ (fun w => (P.blocks w).oppositeUnipotentSubgroup (C.unitary.B w))).comap
    (MulEquiv.piUnits.toMonoidHom.comp C.matrixUnit)

private theorem continuous_matrixComponents :
    Continuous (MulEquiv.piUnits.toMonoidHom.comp C.matrixUnit) :=
  ContinuousMulEquiv.piUnits.continuous.comp C.continuous_matrixUnit

/-- The block upper unitriangular radical is closed. -/
theorem isClosed_standardRadical (P : StandardLeviShape C.unitary) :
    IsClosed (C.standardRadical P : Set C.G) :=
  (isClosed_set_pi fun w _ => (P.blocks w).isClosed_unipotentSubgroup (C.unitary.B w)).preimage
    C.continuous_matrixComponents

/-- A positive parameter is the value of the diagonal cocharacter at `π`.
For the upper Borel, nonnegative simple-root pairings mean weakly decreasing
exponents. Its Levi blocks are exactly the consecutive blocks of equal exponents. -/
structure PositiveElementaryParameter (π : Sˣ) where
  t : C.T
  weight : C.unitary.W → Fin n → ℤ
  positive (w : C.unitary.W) : Antitone (weight w)
  diagonal (w : C.unitary.W) (i : Fin n) :
    C.linearMatrix t.val i i w = C.scalar ((π ^ weight w i : Sˣ) : S) w
  shape : StandardLeviShape C.unitary
  weight_eq_iff (w : C.unitary.W) (i j : Fin n) :
    weight w i = weight w j ↔ (shape.blocks w).coordinateBlock i = (shape.blocks w).coordinateBlock j

end SimilitudeModel

universe u v z w a b r c d e

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (D : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n)

/-- A positive pair `t = ϖ^τ`, `u = ϖ^υ` with `t = (u σ)^l` after base extension.
The two standard Levis use the same blocks under scalar extension. -/
structure SimilitudeElementaryParameter where
  uniformizer : Fˣ
  ord_uniformizer : (LocalFieldData.ofInstances F).ord (uniformizer : F) = 1
  base : D.base.PositiveElementaryParameter uniformizer
  upper : D.upper.PositiveElementaryParameter (Units.map (algebraMap F D.extension.L) uniformizer)
  norm_eq : D.norm upper.t.val = D.baseChange base.t.val
  blocks_eq (w : D.upper.unitary.W) : upper.shape.blocks w = base.shape.blocks (D.componentSource w)

namespace SimilitudeElementaryParameter

variable {D} (p : SimilitudeElementaryParameter D)

/-- The ordinary Levi centralizing the cocharacter. -/
abbrev leviF : Subgroup D.base.G := D.base.standardLevi p.base.shape

/-- The scalar-extended Levi centralizing the cocharacter. -/
abbrev leviL : Subgroup D.upper.G := D.upper.standardLevi p.upper.shape

/-- The strict cocharacter locus used to separate spherical traces. -/
def IsRegular : Prop := ∀ w, StrictAnti (p.base.weight w)

end SimilitudeElementaryParameter

variable {D}

/-- A compact open Iwahori-factorized subgroup inside the saturation level, with the
same intersection with the Levi. The saturation level itself can be factorized. -/
def HasElementaryIwahori {G : Type*} [Group G] [TopologicalSpace G]
    (K : CompactOpenLevel G) (N M Nbar : Subgroup G) (t : G) : Prop :=
  ∃ J : CompactOpenLevel G, J.subgroup ≤ K.subgroup ∧ J.subgroup ⊓ M = K.subgroup ⊓ M ∧
    Jacquet.IsIwahoriContraction J.openSubgroup N M Nbar t

/-- A geometric fixed-point presentation of the Levi levels. `level` supplies
Frobenius stability and both Lang conditions. The large group's block matrices
and multipliers extend the actual upper Levi coordinates. -/
structure ElementaryLeviLevel {A : Type c} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [T2Space A]
    (p : SimilitudeElementaryParameter D)
    (KF : CompactOpenLevel D.base.G) (KL : CompactOpenLevel D.upper.G) where
  level : KottwitzLevel A
  degree_eq : level.l = D.degree
  continuous_frobenius : Continuous level.σ
  twist : KottwitzTwist level.l
  fixedF : p.leviF ≃ₜ* level.G
  fixedL : p.leviL ≃ₜ* level.GE
  extend (m : p.leviF) :
    ∃ x : p.leviL, x.val = D.baseChange m.val ∧ fixedL x = level.includeFixed (fixedF m)
  action (m : p.leviL) :
    ∃ x : p.leviL, x.val = D.action m.val ∧ fixedL x = level.theta twist (fixedL m)
  base_level : level.K.comap fixedF.toMonoidHom = KF.subgroup.comap p.leviF.subtype
  upper_level : level.KE.comap fixedL.toMonoidHom = KL.subgroup.comap p.leviL.subtype
  coefficientField : D.upper.unitary.W → Type d
  [field : ∀ w, Field (coefficientField w)]
  coefficientMap (w : D.upper.unitary.W) : D.upper.unitary.B w →+* coefficientField w
  matrixChart (w : D.upper.unitary.W) :
    A →* (p.upper.shape.blocks w).leviSubgroup (coefficientField w)
  matrix_fixed (m : p.leviL) (w : D.upper.unitary.W) :
    (matrixChart w (fixedL m : A)).val =
      Units.map (RingHom.mapMatrix (coefficientMap w)).toMonoidHom
        (MulEquiv.piUnits (D.upper.matrixUnit m.val) w)
  multiplierRing : Type e
  [commRing : CommRing multiplierRing]
  multiplierMap : D.extension.L →+* multiplierRing
  multiplierMap_injective : Function.Injective multiplierMap
  multiplierChart : A →* multiplierRingˣ
  multiplier_fixed (m : p.leviL) :
    multiplierChart (fixedL m : A) = Units.map multiplierMap.toMonoidHom (D.upper.multiplier m.val)

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

variable (p : SimilitudeElementaryParameter D)
  (KF : CompactOpenLevel D.base.G) (KL : CompactOpenLevel D.upper.G)

/-- The ordinary elementary function, with `K_F` measured in the ambient
hyperspecial normalization. -/
def elementaryFunction
    (hopen : IsOpen (elementarySupport KF p.leviF p.base.t.val 1)) : SchwartzBruhat D.base.G :=
  elementaryTest KF p.leviF p.base.t.val 1 D.base.normalizedHaar
    (D.base.isClosed_standardLevi p.base.shape) (by change Continuous (id : D.base.G → D.base.G); exact continuous_id) hopen

/-- The twisted elementary function, expressed on the group coordinate of the
`σ`-component, with `K_L` measured in the ambient hyperspecial normalization. -/
def twistedElementaryFunction (hσ : Continuous D.action)
    (hopen : IsOpen (elementarySupport KL p.leviL p.upper.t.val D.action)) :
    SchwartzBruhat D.upper.G :=
  elementaryTest KL p.leviL p.upper.t.val D.action D.upper.normalizedHaar
    (D.upper.isClosed_standardLevi p.upper.shape) hσ hopen

variable (D) in
/-- Labesse's matching of elementary functions on regular semisimple stable classes,
using compatible cyclic Levi levels and positive parameters of exact cyclic norm. -/
def UnramifiedSimilitudeRegularElementaryMatching : Prop :=
  ∀ (p : SimilitudeElementaryParameter D)
    (KF : CompactOpenLevel D.base.G) (KL : CompactOpenLevel D.upper.G)
    (A : Type c) [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A],
    ElementaryLeviLevel.{u, v, z, w, a, b, r, c, d, e} (A := A) p KF KL →
    HasElementaryIwahori KF (D.base.standardRadical p.base.shape) p.leviF
      (D.base.standardOppositeRadical p.base.shape) p.base.t.val →
    HasElementaryIwahori KL (D.upper.standardRadical p.upper.shape) p.leviL
      (D.upper.standardOppositeRadical p.upper.shape) p.upper.t.val →
    ∀ (hσ : Continuous D.action)
      (hoF : IsOpen (elementarySupport KF p.leviF p.base.t.val 1))
      (hoL : IsOpen (elementarySupport KL p.leviL p.upper.t.val D.action)),
      RegularStableMatching D (elementaryFunction p KF hoF) (twistedElementaryFunction p KL hσ hoL)

end Langlands.BaseChange.Unitary
