import Langlands.Algebra.FullWittCovectorModule

/-! # Operators and coefficient maps on full Witt covectors -/

noncomputable section

open Filter

namespace Langlands.WittCovector.Full

universe u v

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
variable {R : Type v} [CommRing R] [CharP R p] [Algebra k R]

local notation "W" => WittVector p
local notation "σ" => WittVector.frobeniusEquiv p k
local notation "FiniteCovectors" => EventuallyZero p k R
local notation "Covectors" => Full p R
local notation "entry" => WittCovector.coeff p k R

omit [CharP R p] in
private theorem pow_mem_tail (B : TailBound R) {x : ℕ → R} (hx : B.Contains x) :
    B.Contains (fun i => x i ^ p) := by
  intro i hi
  exact B.ideal.pow_mem_of_mem (hx i hi) p (Fact.out : Nat.Prime p).pos

private theorem shift_mem_tail (B : TailBound R) {x : ℕ → R} (hx : B.Contains x) :
    B.Contains (fun i => x (i + 1)) :=
  fun i hi => hx (i + 1) (hi.trans (Nat.le_succ i))

private def frobeniusFun (x : Covectors) : Covectors :=
  ⟨fun i => x.coeff i ^ p, x.exists_tailBound.imp (fun B h => pow_mem_tail B h)⟩

private def verschiebungFun (x : Covectors) : Covectors :=
  ⟨fun i => x.coeff (i + 1), x.exists_tailBound.imp (fun B h => shift_mem_tail B h)⟩

private theorem Approximates.frobenius {B : TailBound R} {s : ℕ → FiniteCovectors} {x : Covectors}
    (h : Approximates B s x) :
    Approximates B (fun n => WittCovector.frobenius p k R (s n)) (frobeniusFun x) where
  tail := pow_mem_tail B h.tail
  tails n i hi := by
    rw [WittCovector.frobenius_coeff]
    exact pow_mem_tail B (h.tails n) i hi
  eventually_eq i := (h.eventually_eq i).mono fun n hn => by
    change entry (WittCovector.frobenius p k R (s n)) i = x.coeff i ^ p
    rw [WittCovector.frobenius_coeff, hn]

private theorem Approximates.verschiebung {B : TailBound R} {s : ℕ → FiniteCovectors} {x : Covectors}
    (h : Approximates B s x) :
    Approximates B (fun n => WittCovector.verschiebung p k R (s n)) (verschiebungFun x) where
  tail := shift_mem_tail B h.tail
  tails n i hi := by
    rw [WittCovector.verschiebung_coeff]
    exact shift_mem_tail B (h.tails n) i hi
  eventually_eq i := (h.eventually_eq (i + 1)).mono fun n hn => by
    change entry (WittCovector.verschiebung p k R (s n)) i = x.coeff (i + 1)
    rw [WittCovector.verschiebung_coeff, hn]

/-- Frobenius on full covectors raises each coordinate to its `p`th power. -/
def frobenius : Covectors →ₛₗ[(σ).toRingHom] Covectors where
  toFun := frobeniusFun
  map_add' x y := by
    rw [add_def, add_def]
    obtain ⟨B, hx, hy⟩ := exists_common_tailBound x y
    have hX := Approximates.cutoffs (k := k) hx
    have hY := Approximates.cutoffs (k := k) hy
    exact (hX.add hY).frobenius.unique
      (by simpa only [map_add] using hX.frobenius.add hY.frobenius)
  map_smul' a x := by
    change frobeniusFun (smul a x) = smul (σ a) (frobeniusFun x)
    obtain ⟨B, hx⟩ := x.exists_tailBound
    have h := Approximates.cutoffs (k := k) hx
    have he : (fun n => WittCovector.frobenius p k R (a • x.cutoff p k n)) =
        fun n => σ a • WittCovector.frobenius p k R (x.cutoff p k n) :=
      funext fun n => (WittCovector.frobenius p k R).map_smulₛₗ a (x.cutoff p k n)
    apply (h.smul a).frobenius.unique
    rw [he]
    exact h.frobenius.smul (σ a)

/-- Verschiebung on full covectors drops entry zero and shifts the rest
toward zero. -/
def verschiebung : Covectors →ₛₗ[(σ).symm.toRingHom] Covectors where
  toFun := verschiebungFun
  map_add' x y := by
    rw [add_def, add_def]
    obtain ⟨B, hx, hy⟩ := exists_common_tailBound x y
    have hX := Approximates.cutoffs (k := k) hx
    have hY := Approximates.cutoffs (k := k) hy
    exact (hX.add hY).verschiebung.unique
      (by simpa only [map_add] using hX.verschiebung.add hY.verschiebung)
  map_smul' a x := by
    change verschiebungFun (smul a x) = smul ((σ).symm a) (verschiebungFun x)
    obtain ⟨B, hx⟩ := x.exists_tailBound
    have h := Approximates.cutoffs (k := k) hx
    have he : (fun n => WittCovector.verschiebung p k R (a • x.cutoff p k n)) =
        fun n => (σ).symm a • WittCovector.verschiebung p k R (x.cutoff p k n) :=
      funext fun n => (WittCovector.verschiebung p k R).map_smulₛₗ a (x.cutoff p k n)
    apply (h.smul a).verschiebung.unique
    rw [he]
    exact h.verschiebung.smul ((σ).symm a)

@[simp]
theorem frobenius_coeff (x : Covectors) (i : ℕ) :
    ((frobenius (k := k)) x).coeff i = x.coeff i ^ p := rfl

@[simp]
theorem verschiebung_coeff (x : Covectors) (i : ℕ) :
    ((verschiebung (k := k)) x).coeff i = x.coeff (i + 1) := rfl

@[simp]
theorem frobenius_ofEventuallyZero (x : FiniteCovectors) :
    frobenius (k := k) (ofEventuallyZero x) =
      ofEventuallyZero (WittCovector.frobenius p k R x) := by
  apply Full.ext
  intro i
  simp only [frobenius_coeff, ofEventuallyZero_coeff, WittCovector.frobenius_coeff]

@[simp]
theorem verschiebung_ofEventuallyZero (x : FiniteCovectors) :
    verschiebung (k := k) (ofEventuallyZero x) =
      ofEventuallyZero (WittCovector.verschiebung p k R x) := by
  apply Full.ext
  intro i
  simp only [verschiebung_coeff, ofEventuallyZero_coeff, WittCovector.verschiebung_coeff]

private theorem Approximates.nsmul {B : TailBound R} {s : ℕ → FiniteCovectors} {x : Covectors}
    (h : Approximates B s x) (m : ℕ) : Approximates B (fun n => m • s n) (m • x) := by
  induction m with
  | zero => simpa only [zero_nsmul] using Approximates.zero (k := k) B
  | succ m ih => simpa only [succ_nsmul, add_def] using ih.add h

theorem frobenius_verschiebung (x : Covectors) :
    frobenius (k := k) (verschiebung (k := k) x) = p • x := by
  obtain ⟨B, hx⟩ := x.exists_tailBound
  have h := Approximates.cutoffs (k := k) hx
  exact h.verschiebung.frobenius.unique
    (by simpa only [WittCovector.frobenius_verschiebung] using h.nsmul p)

theorem verschiebung_frobenius (x : Covectors) :
    verschiebung (k := k) (frobenius (k := k) x) = p • x := by
  obtain ⟨B, hx⟩ := x.exists_tailBound
  have h := Approximates.cutoffs (k := k) hx
  exact h.frobenius.verschiebung.unique
    (by simpa only [WittCovector.verschiebung_frobenius] using h.nsmul p)

section CoefficientMap

variable {S : Type v} [CommRing S] [CharP S p] [Algebra k S]

private def mapBound (f : R →ₐ[k] S) (B : TailBound R) : TailBound S where
  ideal := B.ideal.map f.toRingHom
  start := B.start
  exponent := B.exponent
  nilpotent := by rw [← Ideal.map_pow, B.nilpotent, Ideal.map_bot]

private theorem map_mem_tail (f : R →ₐ[k] S) (B : TailBound R) {x : ℕ → R}
    (hx : B.Contains x) : (mapBound f B).Contains (fun i => f (x i)) :=
  fun i hi => Ideal.mem_map_of_mem f.toRingHom (hx i hi)

private def mapFun (f : R →ₐ[k] S) (x : Covectors) : Full p S :=
  ⟨fun i => f (x.coeff i), by
    obtain ⟨B, hx⟩ := x.exists_tailBound
    exact ⟨mapBound f B, map_mem_tail f B hx⟩⟩

private theorem Approximates.map {B : TailBound R} {s : ℕ → FiniteCovectors} {x : Covectors}
    (h : Approximates B s x) (f : R →ₐ[k] S) :
    Approximates (mapBound f B) (fun n => WittCovector.map p k f (s n)) (mapFun f x) where
  tail := map_mem_tail f B h.tail
  tails n i hi := by
    rw [WittCovector.map_coeff]
    exact map_mem_tail f B (h.tails n) i hi
  eventually_eq i := (h.eventually_eq i).mono fun n hn => by
    change WittCovector.coeff p k S (WittCovector.map p k f (s n)) i = f (x.coeff i)
    rw [WittCovector.map_coeff, hn]

/-- Applying a coefficient algebra map gives a Witt-linear map of full covectors. -/
def map (f : R →ₐ[k] S) : Covectors →ₗ[W k] Full p S where
  toFun := mapFun f
  map_add' x y := by
    rw [add_def, add_def]
    obtain ⟨B, hx, hy⟩ := exists_common_tailBound x y
    have hX := Approximates.cutoffs (k := k) hx
    have hY := Approximates.cutoffs (k := k) hy
    exact ((hX.add hY).map f).unique (by simpa only [map_add] using (hX.map f).add (hY.map f))
  map_smul' a x := by
    change mapFun f (smul a x) = smul a (mapFun f x)
    obtain ⟨B, hx⟩ := x.exists_tailBound
    have h := Approximates.cutoffs (k := k) hx
    exact ((h.smul a).map f).unique (by simpa only [map_smul] using (h.map f).smul a)

@[simp]
theorem map_coeff (f : R →ₐ[k] S) (x : Covectors) (i : ℕ) :
    (map f x).coeff i = f (x.coeff i) := rfl

@[simp]
theorem map_ofEventuallyZero (f : R →ₐ[k] S) (x : FiniteCovectors) :
    map f (ofEventuallyZero x) = ofEventuallyZero (WittCovector.map p k f x) := by
  apply Full.ext
  intro i
  simp only [map_coeff, ofEventuallyZero_coeff, WittCovector.map_coeff]

theorem map_injective (f : R →ₐ[k] S) (hf : Function.Injective f) :
    Function.Injective (map (p := p) f) := by
  intro x y he
  apply Full.ext
  intro i
  exact hf (congrArg (fun z : Full p S => z.coeff i) he)

@[simp]
theorem map_id : map (AlgHom.id k R) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Full.ext
  intro i
  rfl

theorem map_comp {T : Type v} [CommRing T] [CharP T p] [Algebra k T]
    (f : R →ₐ[k] S) (g : S →ₐ[k] T) : map (g.comp f) = (map g).comp (map f) := by
  apply LinearMap.ext
  intro x
  apply Full.ext
  intro i
  rfl

@[simp]
theorem map_frobenius (f : R →ₐ[k] S) (x : Covectors) :
    map f (frobenius (k := k) x) = frobenius (k := k) (map f x) := by
  apply Full.ext
  intro i
  simp only [map_coeff, frobenius_coeff, map_pow]

@[simp]
theorem map_verschiebung (f : R →ₐ[k] S) (x : Covectors) :
    map f (verschiebung (k := k) x) = verschiebung (k := k) (map f x) := by
  apply Full.ext
  intro i
  rfl

end CoefficientMap

end Langlands.WittCovector.Full
