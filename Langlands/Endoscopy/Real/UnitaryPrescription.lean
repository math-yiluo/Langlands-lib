import Langlands.Endoscopy.Real.AngularCharacter
import Langlands.Endoscopy.Real.CMQuadraticParity
import Langlands.Endoscopy.Parameter.GlobalGL
import Langlands.Endoscopy.GLTwist
import Langlands.Endoscopy.Real.ConsecutiveLocalFormProductsProof
import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.IdealClass

/-! # A conditional two-field prescription for twisted unitary data -/

noncomputable section
set_option autoImplicit false

open NumberField IsDedekindDomain Langlands.ClassFieldTheory.Global
open scoped NumberField Classical

namespace Langlands.Endoscopy.Real.Unitary
open Parameter Parameter.GlobalGL Parameter.LocalKind

universe u

/-- The two positive ranks and embedding signatures of a nonsimple twisted datum. -/
structure Datum where
  n : Bool → ℕ+
  κ : Bool → ℂ
  sign : ∀ b, κ b = 1 ∨ κ b = -1
  opposite : (-1 : ℂ) ^ ((n false : ℕ) - 1) * κ false =
    -((-1 : ℂ) ^ ((n true : ℕ) - 1) * κ true)

namespace Datum
variable (D : Datum)

abbrev Index := (b : Bool) × Fin (D.n b)

def rank : ℕ := D.n false + (D.n true : ℕ)

def η (b : Bool) : ℂ := (-1 : ℂ) ^ ((D.n b : ℕ) - 1) * D.κ b

/-- Doubled weights in the discrete parameter before the embedding, and its twist. -/
structure Profile where
  e : Bool → ℤ
  m : ∀ b, Fin (D.n b) → ℤ
  embedding : ∀ b, (-1 : ℂ) ^ (e b) = D.κ b
  standard : ∀ b i, (-1 : ℂ) ^ (m b i) = (-1 : ℂ) ^ ((D.n b : ℕ) - 1)
  discrete : ∀ b, Function.Injective (m b)

variable {D}

def Profile.weight (P : D.Profile) (i : D.Index) := P.m i.1 i.2 + P.e i.1

theorem Profile.weight_sign (P : D.Profile) (i : D.Index) :
    (-1 : ℂ) ^ (P.weight i) = D.η i.1 := by
  rw [Profile.weight, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), P.standard, P.embedding]
  rfl

/-- Separation in both standard images and in their twisted direct sum. -/
def Profile.Gap (P : D.Profile) (t : ℕ) : Prop :=
  (∀ b i j, i ≠ j → 2 * (t : ℤ) < |P.m b i - P.m b j|) ∧
  ∀ i j, i ≠ j → 2 * (t : ℤ) < |P.weight i - P.weight j|

end Datum

/-- A pointed CM extension and the full inverse image of the finite exceptional set. -/
structure Base where
  K : Type u
  E : Type u
  [fieldK : Field K]
  [fieldE : Field E]
  [numberK : NumberField K]
  [numberE : NumberField E]
  [totallyReal : IsTotallyReal K]
  [totallyComplex : IsTotallyComplex E]
  [alg : Algebra K E]
  [quadratic : Algebra.IsQuadraticExtension K E]
  σ : E ≃ₐ[K] E
  nontrivial : σ ≠ 1
  sq : σ * σ = 1
  u₀ : InfinitePlace K
  inf : InfinitePlace K ≃ InfinitePlace E
  above : ∀ v, infinitePlaceBelow (K := K) (inf v) = v
  S : Finset (Prime K)
  T : Finset (Prime E)
  retained : ∀ w, w ∈ T ↔ finitePlaceBelow (K := K) w ∈ S
  outside : ∀ v ∉ S, Unramified K E v

attribute [instance] Base.fieldK Base.fieldE Base.numberK Base.numberE Base.totallyReal
  Base.totallyComplex Base.alg Base.quadratic

namespace Base
variable (F : Base.{u})

abbrev Aux := {v : InfinitePlace F.K // v ≠ F.u₀}

abbrev twist (D : Datum) := glTwist F.σ D.rank F.sq

def conjugate (x : IdeleGroup F.E) : IdeleGroup F.E :=
  let e := relativeIdeleBaseChangeMulEquiv (K := F.K) (L := F.E)
  e (RelativeIdeleGroup.conjugationIdele F.K F.E F.σ (e.symm x))

def coord (v : InfinitePlace F.K) :=
  Units.mapEquiv (InfinitePlace.Completion.ringEquivComplexOfIsComplex
    (IsTotallyComplex.isComplex (F.inf v))).toMulEquiv

def archIn (v : InfinitePlace F.K) (z : ℂˣ) : IdeleGroup F.E :=
  IdeleGroup.infinitePlaceIdele (F.inf v) ((F.coord v).symm z)

/-- The conjugate self-dual part of the unitary Hecke dual. -/
structure Hecke where
  χ : IdeleGroup F.E →ₜ* ℂˣ
  unitary : ∀ x, ‖(χ x : ℂ)‖ = 1
  principal : ∀ a, χ (IdeleGroup.principalIdele F.E a) = 1
  selfDual : ∀ x, χ (F.conjugate x) = (χ x)⁻¹

variable {F}

def Hecke.eval (χ : F.Hecke) (x : IdeleGroup F.E) : ℂ := χ.χ x

def Hecke.Sign (χ : F.Hecke) (ε : ℂ) : Prop :=
  ∀ x, χ.eval (IdeleGroup.extension F.K F.E x) =
    if ε = 1 then 1 else quadraticIdeleNormSign F.K F.E x

def Hecke.Spherical (χ : F.Hecke) (w : Prime F.E) : Prop :=
  ∀ x ∈ (w.adicCompletionIntegers F.E).units, χ.eval (IdeleGroup.finitePlaceIdele w x) = 1

variable (F)

theorem auxCard : Fintype.card F.Aux = Module.finrank ℚ F.K - 1 := by
  rw [← realCount F.K, ← Fintype.card_subtype_eq F.u₀]
  exact Fintype.card_subtype_compl (fun v => v = F.u₀)

def profileAt {D : Datum} (P : D.Profile) (Q : F.Aux → D.Profile)
    (v : InfinitePlace F.K) : D.Profile :=
  if h : v = F.u₀ then P else Q ⟨v, h⟩

def archValue (v : InfinitePlace F.K) (a : F.Eˣ) : ℂˣ :=
  F.coord v (IdeleGroup.infiniteComponent (F.inf v) (IdeleGroup.principalIdele F.E a))

def finValue (w : Prime F.E) (a : F.Eˣ) :=
  IdeleGroup.finiteComponent w (IdeleGroup.principalIdele F.E a)

def IntegralAway (B : Finset (Prime F.E)) (a : F.Eˣ) : Prop :=
  ∀ w ∉ B, F.finValue w a ∈ (w.adicCompletionIntegers F.E).units

variable {F}

def Hecke.fin (χ : F.Hecke) (w : Prime F.E) (a : F.Eˣ) :=
  χ.eval (IdeleGroup.finitePlaceIdele w (F.finValue w a))

/-- The finite components compensate the specified weights on every principal idèle. -/
def Hecke.Matches (χ : F.Hecke) (m : InfinitePlace F.K → ℤ) (ε : ℂ) : Prop :=
  χ.Sign ε ∧ (∀ v z, χ.eval (F.archIn v z) = angularCharacter (m v) z) ∧
  (∀ w ∉ F.T, χ.Spherical w) ∧
  ∀ (a : F.Eˣ) (B : Finset (Prime F.E)), F.T ⊆ B → F.IntegralAway B a →
    (∏ v, angularCharacter (m v) (F.archValue v a)) * ∏ w ∈ B, χ.fin w a = 1

variable (F) (D : Datum)

/-- Embedding characters and the lines in the embedded standard representation. -/
structure Characters where
  χ : Bool → F.Hecke
  μ : D.Index → F.Hecke

variable {F D}

namespace Characters
variable (X : F.Characters D)

/-- Evaluate the untwisted determinant on a lift of each rational central S-unit. -/
def Centre (p : InfinitePlace F.K → D.Profile) : Prop :=
  ∀ (b : Bool) (y : F.Eˣ), F.IntegralAway F.T (y / Units.mapEquiv F.σ.toMulEquiv y) →
    (∏ v, ∏ i, angularCharacter ((p v).m b i) (F.archValue v y)) *
      (∏ w ∈ F.T, ∏ i : Fin (D.n b),
        (X.μ ⟨b,i⟩).fin w y / (X.χ b).fin w y) = 1

/-- The labelling of the lines need not be the same at different real places. -/
def Fits (p : InfinitePlace F.K → D.Profile) : Prop :=
  (∀ b, (X.χ b).Matches (fun v => (p v).e b) (D.κ b)) ∧
  (∃ r : ∀ (_ : InfinitePlace F.K) b, Equiv.Perm (Fin (D.n b)),
    ∀ i : D.Index, (X.μ i).Matches (fun v => (p v).weight ⟨i.1, r v i.1 i.2⟩) (D.η i.1)) ∧
  X.Centre p

end Characters

variable (F)

/-- Rank-one unitary cuspidal labels fixed by conjugate duality. -/
def cusp : CuspidalData where
  Class m := { _χ : F.Hecke // m = 1 }
  dual _ := id
  involutive _ _ := rfl

variable {F}

def Hecke.label (χ : F.Hecke) : F.cusp.Class 1 := ⟨χ, rfl⟩

def Hecke.block (χ : F.Hecke) : Block F.cusp.Class := ⟨1, χ.label, 1⟩

def Characters.sum (X : F.Characters D) : FormalSum F.cusp.Class :=
  Finset.univ.val.map fun i => (X.μ i).block

def Characters.part (X : F.Characters D) (b : Bool) : FormalSum F.cusp.Class :=
  Finset.univ.val.map fun i : Fin (D.n b) => (X.μ ⟨b,i⟩).block

/-- Rank-one Artin localization along a specified inclusion of the local units. -/
structure LocalLines (F : Base.{u}) (k : LocalKind) (W : Type*) [Group W] [TopologicalSpace W]
    (j : W → IdeleGroup F.E) where
  loc : Components F.cusp k W
  formula : ∀ χ : F.Hecke, ∃ φ : LRep k W 1,
    lClassOf φ = loc 1 χ.label ∧ TemperedL φ ∧
    ∀ t, (φ.val t).val 0 0 = χ.eval (j (weilProj k W t))

variable (F)

structure RealAt (v : InfinitePlace F.K) where
  L : LocalLines F archimedean ℂˣ (F.archIn v)
  C : ConjugationData ℂˣ
  conj : C.c = Units.mapEquiv Complex.conjAe.toMulEquiv
  square : C.d = -1
  acts : ∀ z, F.conjugate (F.archIn v z) = F.archIn v (C.c z)

abbrev LocalK (v : Prime F.K) := (v.adicCompletion F.K)ˣ
abbrev LocalE (w : Prime F.E) := (w.adicCompletion F.E)ˣ

def fromBase (v : Prime F.K) (x : F.LocalK v) :=
  IdeleGroup.extension F.K F.E (IdeleGroup.finitePlaceIdele v x)

/-- The square of a lift is taken in the base nonnorm class. -/
structure FieldAt (v : Prime F.K) where
  w : Prime F.E
  above : ∀ w' : Prime F.E, finitePlaceBelow (K := F.K) w' = v ↔ w' = w
  L : LocalLines F nonarchimedean (F.LocalE w) (IdeleGroup.finitePlaceIdele w)
  C : ConjugationData (F.LocalE w)
  acts : ∀ x, F.conjugate (IdeleGroup.finitePlaceIdele w x) = IdeleGroup.finitePlaceIdele w (C.c x)
  square : ∃ x : F.LocalK v, omegaFin F.K F.E v x = -1 ∧
    IdeleGroup.finitePlaceIdele w C.d = F.fromBase v x

/-- One projection of the split algebra, identified by extension of scalars. -/
structure Branch (v : Prime F.K) where
  w : Prime F.E
  e : ContinuousMulEquiv (F.LocalK v) (F.LocalE w)
  extendsBase : ∀ x, e x = IdeleGroup.finiteComponent w (F.fromBase v x)
  L : LocalLines F nonarchimedean (F.LocalK v) (fun x => IdeleGroup.finitePlaceIdele w (e x))

variable {F} {v : Prime F.K}

def Branch.j (p : F.Branch v) (x : F.LocalK v) := IdeleGroup.finitePlaceIdele p.w (p.e x)

variable (F)

structure SplitAt (v : Prime F.K) where
  p : F.Branch v
  q : F.Branch v
  distinct : p.w ≠ q.w
  above : ∀ w : Prime F.E, finitePlaceBelow (K := F.K) w = v ↔ w = p.w ∨ w = q.w
  exchange : ∀ x, F.conjugate (p.j x) = q.j x
  diagonal : ∀ x, F.fromBase v x = p.j x * q.j x
  trivial : ∀ x, omegaFin F.K F.E v x = 1

/-- Independent local field data and the correspondence for GL₁ only. -/
structure Artin where
  real : ∀ v, F.RealAt v
  finite : ∀ v, F.FieldAt v ⊕ F.SplitAt v

variable {F} {k : LocalKind} {W : Type*} [Group W] [TopologicalSpace W]
  {j : W → IdeleGroup F.E}

def LocalLines.Parity (L : F.LocalLines k W j) (C : ConjugationData W)
    (χ : F.Hecke) (ε : ℂ) : Prop :=
  ∃ φ : LRep k W 1, lClassOf φ = L.loc 1 χ.label ∧
    HasMatrixParity (onL k C) φ.val ε

namespace Characters
variable (X : F.Characters D)

/-- Check the sum and each of its two embedded summands. -/
def OnImages (P : FormalSum F.cusp.Class → ℕ → Prop) : Prop :=
  P X.sum D.rank ∧ ∀ b, P (X.part b) (D.n b)

def Global : Prop :=
  X.OnImages fun s n => degree s = n ∧ Generic s ∧ Elliptic F.cusp s ∧ SelfDual F.cusp s

def Nonsplit (L : F.LocalLines k W j) (C : ConjugationData W) : Prop :=
  (∀ b, L.Parity C (X.χ b) (D.κ b)) ∧ (∀ i, L.Parity C (X.μ i) (D.η i.1)) ∧
  Compatible C L.loc L.loc ∧ X.OnImages fun s n =>
    let t := localize L.loc s
    degree t = n ∧ Generic t ∧ DualSums C t t

def Split (R : F.SplitAt v) : Prop :=
  let C := ConjugationData.untwisted (F.LocalK v)
  Compatible C R.p.L.loc R.q.L.loc ∧
  (∀ b x, (X.χ b).eval (R.p.j x) * (X.χ b).eval (R.q.j x) = 1) ∧
  X.OnImages fun s n =>
    let t := localizeSplit R.p.L.loc R.q.L.loc s
    degree t.1 = n ∧ degree t.2 = n ∧ Generic t.1 ∧ Generic t.2 ∧ DualSums C t.1 t.2

def Finite : F.FieldAt v ⊕ F.SplitAt v → Prop
  | .inl R => X.Nonsplit R.L R.C
  | .inr R => X.Split R

/-- Keep the local data at all finite places, including the whole exceptional set. -/
structure Realized (A : F.Artin) (p : InfinitePlace F.K → D.Profile) : Prop where
  matchesProfile : X.Fits p
  global : X.Global
  arch : ∀ v, X.Nonsplit (A.real v).L (A.real v).C
  finite : ∀ v, X.Finite (A.finite v)

end Characters

variable (F)

/-- The product and the restrictions to the embedded base at the retained primes. -/
def Signed (X : F.Characters D) : Prop :=
  (-1 : ℂ) ^ Module.finrank ℚ F.K * (∏ v ∈ F.S, omegaFin F.K F.E v (-1)) = 1 ∧
  ∀ v ∈ F.S, ∀ x : F.LocalK v,
    (∀ b, (X.χ b).eval (F.fromBase v x) = if D.κ b = 1 then 1 else omegaFin F.K F.E v x) ∧
    (∀ i, (X.μ i).eval (F.fromBase v x) = if D.η i.1 = 1 then 1 else omegaFin F.K F.E v x)

end Base

/-- Every simple line and each positive block has degree strictly below the total. -/
theorem Datum.decrease (D : Datum) : 1 < D.rank ∧ ∀ b, (D.n b : ℕ) < D.rank := by
  have h := (D.n false).pos
  have k := (D.n true).pos
  unfold Datum.rank
  constructor
  · omega
  · intro b
    cases b <;> omega

/-- Actual equality of the real localizations, with their two labelled blocks. -/
def SameReal {D : Datum} {F G : Base.{u}} (A : F.Artin) (B : G.Artin)
    (X : F.Characters D) (Y : G.Characters D) (v : InfinitePlace F.K) (w : InfinitePlace G.K) : Prop :=
  let f := (A.real v).L.loc
  let g := (B.real w).L.loc
  localize f X.sum = localize g Y.sum ∧
    ∀ b, f 1 (X.χ b).label = g 1 (Y.χ b).label ∧ localize f (X.part b) = localize g (Y.part b)

/-- A common parameter, including the embedding characters, at every auxiliary place. -/
structure Synchronized {D : Datum} (P Q : D.Profile) (t d : ℕ) {F G : Base.{u}}
    (A : F.Artin) (B : G.Artin) (X : F.Characters D) (Y : G.Characters D) : Prop where
  gap : Q.Gap t
  first : X.Realized A (F.profileAt P (fun _ => Q))
  second : Y.Realized B (G.profileAt P (fun _ => Q))
  distinguished : SameReal A B X Y F.u₀ G.u₀
  auxiliary : ∀ a : F.Aux, ∀ b : G.Aux, SameReal A B X Y a.val b.val
  signs : F.Signed X ∧ G.Signed Y
  counts : Fintype.card F.Aux = d - 1 ∧ Fintype.card G.Aux = d
  consecutive : Fintype.card G.Aux = Fintype.card F.Aux + 1

/-- Supply the two fields, quadratic character laws, a joint choice of Hecke characters
and the local GL₁ realization. Preserve those choices throughout the reduction. -/
def TwoFieldPrescriptionStatement : Prop :=
  ∀ (D : Datum) (P Q : D.Profile) (t d : ℕ) (F G : Base.{u})
    (A : F.Artin) (B : G.Artin) (X : F.Characters D) (Y : G.Characters D),
    2 ≤ d → Module.finrank ℚ F.K = d → Module.finrank ℚ G.K = d + 1 →
    CharacterLaws F.K F.E → CharacterLaws G.K G.E → Q.Gap t →
    X.Fits (F.profileAt P (fun _ => Q)) → Y.Fits (G.profileAt P (fun _ => Q)) →
    Synchronized P Q t d A B X Y

/-- Independent product identities, proportionalities and nonzero tests are still needed. -/
theorem Synchronized.compare {D : Datum} {P Q : D.Profile} {t d : ℕ} {F G : Base.{u}}
    {A : F.Artin} {B : G.Artin} {X : F.Characters D} {Y : G.Characters D}
    (h : Synchronized P Q t d A B X Y)
    (f : LocalFormFamily F.Aux ↥F.S) (g : LocalFormFamily G.Aux ↥G.S) (c b : ℂ)
    (hf : f.ProductIdentity) (hf' : f.LocalIdentities c b)
    (hg : g.ProductIdentity) (hg' : g.LocalIdentities c b) :
    c = 1 ∧ b = 1 ∧ f.RealFormsAgree ∧ g.RealFormsAgree :=
  consecutiveLocalFormProducts f g c b h.consecutive hf hf' hg hg'

end Langlands.Endoscopy.Real.Unitary
